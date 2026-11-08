module

public import MCHammer.Smv.Parser
public import Std.Data.HashSet

@[expose] public section

/-!
# Flattening SMV modules

The untrusted instantiation of the modules of a file (`Smv/Parser`) from `MODULE main` into one
`RawModule` (`flatten`), as NuSMV's `flatten_hierarchy` does. A variable `x : M(a₁, …, aₙ)` of a
module adds the sections of `M` with every name `y` that `M` declares (a variable, an input, a
`DEFINE`, or an instance) renamed `x.y`, and every formal parameter replaced by its actual
parameter, an expression of the instantiating module. Specifications keep their `NAME`s, renamed
the same way. Words that `M` does not declare, such as symbolic constants, are kept.
-/

namespace MCHammer
namespace Smv
namespace Parser

/-- `r` with every word `w` replaced by `f w`, read in the next state under `next(…)`. -/
partial def Raw.substWith (f : Nat → Except String Raw) : Raw → Except String Raw
  | .word w => f w
  | .nextWord w => do (← f w).shift
  | .not a => return .not (← a.substWith f)
  | .neg a => return .neg (← a.substWith f)
  | .toint a => return .toint (← a.substWith f)
  | .temporal op a => return .temporal op (← a.substWith f)
  | .bin op l r => return .bin op (← l.substWith f) (← r.substWith f)
  | .mem l r => return .mem (← l.substWith f) (← r.substWith f)
  | .temporal2 op l r => return .temporal2 op (← l.substWith f) (← r.substWith f)
  | .ite c t e => return .ite (← c.substWith f) (← t.substWith f) (← e.substWith f)
  | .set elems => return .set (← elems.mapM (·.substWith f))
  | r => .ok r

/-- The words of the flattened module, numbered as the lexer numbered those of the file. -/
structure Words where
  words : Array String
  index : Std.HashMap String Nat

def Words.intern (t : Words) (s : String) : Nat × Words :=
  match t.index[s]? with
  | some n => (n, t)
  | none => (t.words.size, { words := t.words.push s, index := t.index.insert s t.words.size })

/-- Instances nested deeper than this are taken to instantiate themselves. -/
def maxDepth : Nat := 256

/-- Add to `out` the sections of `m`, instantiated as `pre` (`""` for `main`) with the actual
parameters `actuals`, and its instances. -/
partial def instantiate (mods : Std.HashMap Nat RawModule) (depth : Nat) (pre : String)
    (m : RawModule) (actuals : Array Raw) (st : Words × RawModule) :
    Except String (Words × RawModule) := do
  if depth > maxDepth then throw "modules instantiate each other without end"
  let (words0, out) := st
  let text (w : Nat) := words0.words.getD w ""
  let declared : Std.HashSet String := Std.HashSet.ofList <| (m.vars.toList ++ m.ivars.toList).map
    (text ·.1) ++ m.defines.toList.map (text ·.1) ++ m.instances.toList.map (text ·.1) ++
    m.specs.toList.filterMap (·.name.map text)
  let params : Std.HashMap String Raw := Std.HashMap.ofList <|
    (m.params.toList.map text).zip actuals.toList
  -- The renaming of the words that `m` uses.
  let raws := m.defines.map (·.2) ++ m.assigns.map (·.rhs) ++ m.init ++ m.invar ++ m.trans ++
    m.fairness ++ m.specs.map (·.raw) ++ m.instances.flatMap (·.2.2)
  let used := raws.foldl (fun acc r => r.words acc) <|
    (m.vars ++ m.ivars).map (·.1) ++ m.defines.map (·.1) ++ m.instances.map (·.1) ++
    m.assigns.map (·.var) ++ m.specs.filterMap (·.name)
  let mut words := words0
  let mut renamed : Std.HashMap Nat Raw := {}
  for w in used do
    if renamed.contains w then continue
    let s := text w
    let (head, rest) := match s.splitOn "." with
      | h :: r@(_ :: _) => (h, "." ++ ".".intercalate r)
      | _ => (s, "")
    if let some a := params[head]? then
      if rest.isEmpty then renamed := renamed.insert w a
      else match a with
        | .word v =>
            let (n, ws) := words.intern (words.words.getD v "" ++ rest)
            words := ws
            renamed := renamed.insert w (.word n)
        | _ => throw s!"'{s}': the parameter '{head}' is not an instance"
    else if !pre.isEmpty && declared.contains head then
      let (n, ws) := words.intern (pre ++ "." ++ s)
      words := ws
      renamed := renamed.insert w (.word n)
  let sub (r : Raw) := r.substWith fun w => .ok (renamed.getD w (.word w))
  let name (w : Nat) : Except String Nat := match renamed.getD w (.word w) with
    | .word n => .ok n
    | _ => .error s!"'{text w}' is a parameter bound to an expression, not a name"
  let out := { out with
    vars := out.vars ++ (← m.vars.mapM fun (w, t) => return (← name w, t))
    ivars := out.ivars ++ (← m.ivars.mapM fun (w, t) => return (← name w, t))
    defines := out.defines ++ (← m.defines.mapM fun (w, r) => return (← name w, ← sub r))
    assigns := out.assigns ++ (← m.assigns.mapM fun a => do
      return { a with var := ← name a.var, rhs := ← sub a.rhs })
    init := out.init ++ (← m.init.mapM sub)
    invar := out.invar ++ (← m.invar.mapM sub)
    trans := out.trans ++ (← m.trans.mapM sub)
    fairness := out.fairness ++ (← m.fairness.mapM sub)
    specs := out.specs ++ (← m.specs.mapM fun s => do
      return { s with name := ← s.name.mapM name, raw := ← sub s.raw })
    constants := out.constants ++ m.constants }
  let mut st := (words, out)
  for (x, mod, args) in m.instances do
    let some sub' := mods[mod]? | throw s!"'{text x}': undeclared module '{text mod}'"
    if sub'.params.size != args.size then
      throw s!"'{text x}': module '{text mod}' takes {sub'.params.size} parameters, \
        given {args.size}"
    let args ← args.mapM sub
    let x' := st.1.words.getD (← name x) ""
    st ← instantiate mods (depth + 1) x' sub' args st
  return st

/-- The module `main` of `mods` with its instances flattened, and the words of the result. -/
def flatten (words : Array String) (mods : Array (Nat × RawModule)) :
    Except String (Array String × RawModule) := do
  let mut table : Std.HashMap Nat RawModule := {}
  for (n, m) in mods do
    if table.contains n then throw s!"module '{words.getD n ""}' is declared twice"
    table := table.insert n m
  let some main := table[wordId "main"]? | throw "no MODULE main"
  if !main.params.isEmpty then throw "the module main cannot have parameters"
  if main.instances.isEmpty then return (words, main)
  let index := Std.HashMap.ofList (words.toList.zipIdx)
  let (ws, m) ← instantiate table 0 "" main #[] ({ words, index }, {})
  return (ws.words, m)

end Parser
end Smv
end MCHammer
