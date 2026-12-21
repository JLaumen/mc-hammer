module

public import MCHammer.Smv.Syntax
public import Std.Data.HashMap

@[expose] public section

/-!
# Lexing and parsing SMV files

The untrusted reader of the modules of an SMV file into `RawModule`s, whose names are still words;
`Smv/Flatten` instantiates them from `MODULE main`, and `Smv/Elaborate` gives the result its
meaning. `docs/reference.md` lists the sections and expressions.

Words are lexed as NuSMV lexes identifiers: a letter or `_`, then letters, digits, `_`, `$`, `#`,
and `-`, so that `x-1` is one word and `a->b` reads `a-`, `>`, `b`. A word also takes the `.` of a
flattened name such as `p.x`. Comments are `--` to the end of the line and `/-- … --/`. Every
NuSMV keyword is reserved. The binary operators are the tables `symbolOps`, `wordOps`, and
`ltlOps`, with the precedences of NuSMV's grammar; the unary temporal operators apply to a
comparison (`X a = b` is `X (a = b)`, and `AG a -> b` is `(AG a) -> b`). CTL (`SPEC`, `CTLSPEC`,
and the operators `EX` to `ABG`) is rejected.

Files are large (tens of megabytes, `case` tables of hundreds of thousands of branches), so the
lexer reads bytes and numbers words as it meets them (`Interner`): a token is a kind byte and a
number, and the parser and the elaboration compare numbers rather than strings. A large file is
lexed in parts between lines, concurrently, with the result of lexing it at once. `case` tables
are read without recursion along their branches.
-/

namespace MCHammer
namespace Smv
namespace Parser

/-! ## Tokens -/

/-- The kind of a token: `kEnd` past the last token, a word, a number, or a
symbol, numbered from `3` in the order of `symbolNames`. -/
abbrev Kind := UInt8

def kEnd : Kind := 0
def kWord : Kind := 1
def kNum : Kind := 2

def symbolNames : Array String :=
  #["(", ")", "{", "}", "[", "]", ";", ":", ",", "!", "&", "|", "=", "?", "<", ">", "+", "-", "*",
    "/", "<->", "->", ":=", "!=", "<=", ">=", ".."]

/-- The kind of a symbol. -/
def sym (s : String) : Kind := (3 + symbolNames.idxOf s).toUInt8

def symbolName (k : Kind) : String := symbolNames.getD (k.toNat - 3) "?"

/-- The kinds of the symbols that the parser tests for every token, written out
so that the compiled code compares with literals (checked against `sym`). -/
def kLParen : Kind := 3
def kRParen : Kind := 4
def kLBrace : Kind := 5
def kSemi : Kind := 9
def kColon : Kind := 10
def kComma : Kind := 11
def kBang : Kind := 12
def kQuestion : Kind := 16
def kPlus : Kind := 19
def kMinus : Kind := 20
def kDots : Kind := 29
#guard [("(", kLParen), (")", kRParen), ("{", kLBrace), (";", kSemi), (":", kColon), (",", kComma),
  ("!", kBang), ("?", kQuestion), ("+", kPlus), ("-", kMinus), ("..", kDots)].all
  fun (s, k) => sym s == k

/-- The byte at position `i`, `0` past the end. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def isDigit (c : UInt8) : Bool := c ≥ 48 && c ≤ 57

def isIdentStart (c : UInt8) : Bool := (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) || c == 95

/-- Letters, digits, `_`, `$`, `#`, `-`, and `.`. -/
def isIdentChar (c : UInt8) : Bool :=
  isIdentStart c || isDigit c || c == 36 || c == 35 || c == 45 || c == 46

/-- The classes of the bytes: `1` for white space, `2` for a byte that may
continue a word (`isIdentChar`), `0` otherwise. -/
def byteClasses : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 256 0)
  for c in [0:256] do
    let c := c.toUInt8
    if c == 32 || c == 10 || c == 9 || c == 13 || c == 12 then t := t.set! c.toNat 1
    else if isIdentChar c then t := t.set! c.toNat 2
  return t

@[inline] def byteClass (c : UInt8) : UInt8 := byteAt byteClasses c.toNat

/-- The bytes of `key` from `k` on are those of `b` from `i` on. -/
def sameFrom (key b : ByteArray) (k i : Nat) : Bool :=
  if k < key.size then byteAt key k == byteAt b i && sameFrom key b (k + 1) (i + 1) else true
termination_by key.size - k

/-- The symbols of several bytes, with their kinds. -/
def longSymbols : Array (ByteArray × Kind) :=
  (symbolNames.zipIdx.filter fun (s, _) => s.utf8ByteSize > 1).map fun (s, n) =>
    (s.toUTF8, (n + 3).toUInt8)

/-- The kinds of the one-byte symbols, by byte; `kEnd` for other bytes. -/
def shortSymbols : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 256 0)
  for (s, n) in symbolNames.zipIdx do
    if s.utf8ByteSize == 1 then t := t.set! (byteAt s.toUTF8 0).toNat (n + 3).toUInt8
  return t

/-- The numbers of bytes of the symbols, by kind. -/
def symbolSizes : ByteArray :=
  ⟨#[1, 1, 1] ++ symbolNames.map fun s => s.utf8ByteSize.toUInt8⟩

/-- The bytes that start a symbol of several bytes. -/
def longStarts : ByteArray := Id.run do
  let mut t := ByteArray.mk (Array.replicate 256 0)
  for (s, _) in longSymbols do t := t.set! (byteAt s 0).toNat 1
  return t

/-- The longest symbol at position `i` of `b`, `kEnd` if none starts there. -/
def symbolAt (b : ByteArray) (i : Nat) : Kind :=
  if byteAt longStarts (byteAt b i).toNat == 0 then byteAt shortSymbols (byteAt b i).toNat else go 0
where
  go (j : Nat) : Kind :=
    if h : j < longSymbols.size then
      if sameFrom longSymbols[j].1 b 0 i then longSymbols[j].2 else go (j + 1)
    else byteAt shortSymbols (byteAt b i).toNat
  termination_by longSymbols.size - j

/-- The keywords that start a section of a module in NuSMV. -/
def sections : Array String :=
  #["MODULE", "VAR", "IVAR", "FROZENVAR", "DEFINE", "MDEFINE", "ASSIGN", "INIT", "INVAR", "TRANS",
    "FAIRNESS", "JUSTICE", "COMPASSION", "INVARSPEC", "LTLSPEC", "SPEC", "CTLSPEC", "PSLSPEC",
    "CONSTANTS", "COMPUTE", "ISA", "FUN"]

/-- The words that the parser knows, numbered from `0`: the reserved words (`sections` first),
then `main`, which is a name elsewhere. The reserved words are the keywords of NuSMV 2.7: those
that its manual lists and those of its lexer, which accepts some of the former, such as `integer`,
as names. The LTL operators `X` to `T` and the CTL operators `EX` to `ABG` are consecutive, the
latter reserved only. -/
def knownWords : Array String :=
  sections ++ #["NAME", "case", "esac", "next", "init", "TRUE", "FALSE", "boolean", "xor", "xnor",
    "mod", "in", "union", "toint", "abs", "max", "min", "count", "X", "F", "G", "U", "V", "Y", "Z",
    "H", "O", "S", "T", "word", "unsigned", "signed", "array"] ++
    #["CONSTRAINT", "ITYPE", "SIMPWFF", "NEXTWFF", "CTLWFF", "LTLWFF", "PSLWFF", "COMPWFF",
      "COMPID", "IN", "MIN", "MAX", "MIRROR", "PRED", "PREDICATES", "process", "of", "integer",
      "real", "word1", "bool", "Word", "extend", "resize", "sizeof", "uwconst", "swconst", "READ",
      "WRITE", "CONSTARRAY", "typeof", "self", "EX", "AX", "EF", "AF", "EG", "AG", "E", "A", "BU",
      "EBF", "ABF", "EBG", "ABG"] ++
    #["main"]

/-- Words below this number are reserved. -/
def reservedCount : Nat := knownWords.size - 1

/-- The number of a known word. -/
def wordId (s : String) : Nat := knownWords.idxOf s

/-- The words that the parser tests for every token (checked against `wordId`). -/
def wEsac : Nat := 24
def wS : Nat := 49
def wT : Nat := 50
#guard [("esac", wEsac), ("S", wS), ("T", wT)].all fun (s, w) => wordId s == w

def isReserved (w : Nat) : Bool := w < reservedCount

/-- An FNV-1a hash of the bytes from `i` to `j`. -/
def hashBytes (b : ByteArray) (i j : Nat) (h : UInt64 := 14695981039346656037) : UInt64 :=
  if i < j then hashBytes b (i + 1) j ((h ^^^ (byteAt b i).toUInt64) * 1099511628211) else h
termination_by j - i

/-- The words met so far, numbered in order, by the hash of their bytes. -/
structure Interner where
  keys : Array ByteArray
  index : Std.HashMap UInt64 (List Nat)

/-- The first of the words `ns` whose bytes are those from `i` to `j` of `b`. -/
def Interner.find (t : Interner) (b : ByteArray) (i j : Nat) : List Nat → Option Nat
  | [] => none
  | n :: rest =>
    if t.keys[n]!.size == j - i && sameFrom t.keys[n]! b 0 i then some n else t.find b i j rest

/-- The number of the word made of the bytes from `i` to `j` of `b`, numbering
it if it is new; only a new word is copied. -/
def Interner.intern (t : Interner) (b : ByteArray) (i j : Nat) : Nat × Interner :=
  let h := hashBytes b i j
  let known := t.index.getD h []
  match t.find b i j known with
  | some n => (n, t)
  | none =>
    (t.keys.size,
      { keys := t.keys.push (b.extract i j), index := t.index.insert h (t.keys.size :: known) })

/-- The known words, numbered as in `knownWords`. -/
def Interner.initial : Interner :=
  knownWords.foldl (fun t w => (t.intern w.toUTF8 0 w.utf8ByteSize).2) ⟨#[], {}⟩

/-! ## Syntax trees -/

/-- The unary temporal operators of LTL: `X`, `F`, and `G`. -/
inductive Temporal where
  | next | eventually | always
  deriving Inhabited

/-- The binary temporal operators of LTL: `U` and `V`. -/
inductive Temporal2 where
  | «until» | release
  deriving Inhabited

/-- The temporal logic an expression may use: none or LTL. -/
inductive Logic where
  | none | ltl
  deriving Inhabited, BEq

/-- Expressions and LTL formulas before `DEFINE`s are expanded. A word is a
name, a `DEFINE`, or a symbolic constant, told apart by the elaboration. The
comparisons `!=`, `>`, and `>=` are `=` under `!`, and `<` and `<=` with their
arguments swapped. -/
inductive Raw where
  | bool (value : Bool)
  | num (value : Int)
  | word (id : Nat)
  /-- A word read in the next state. -/
  | nextWord (id : Nat)
  | not (arg : Raw)
  | neg (arg : Raw)
  | bin (op : Smv.BinOp) (left right : Raw)
  /-- `left in right`. -/
  | mem (left right : Raw)
  | ite (cond thenRaw elseRaw : Raw)
  | set (elems : List Raw)
  /-- The integers from `lo` to `hi`, given by literals as in NuSMV. -/
  | range (lo hi : Int)
  /-- `toint(arg)`: `1` and `0` for a truth value, an integer itself. -/
  | toint (arg : Raw)
  | temporal (op : Temporal) (arg : Raw)
  | temporal2 (op : Temporal2) (left right : Raw)
  deriving Inhabited

/-- `next(r)`: read every word of `r` in the next state. -/
partial def Raw.shift : Raw → Except String Raw
  | .word id => .ok (.nextWord id)
  | .nextWord _ => .error "nested next(…)"
  | .not arg => return .not (← arg.shift)
  | .neg arg => return .neg (← arg.shift)
  | .bin op l r => return .bin op (← l.shift) (← r.shift)
  | .mem l r => return .mem (← l.shift) (← r.shift)
  | .ite c t e => return .ite (← c.shift) (← t.shift) (← e.shift)
  | .set elems => return .set (← elems.mapM Raw.shift)
  | .toint arg => return .toint (← arg.shift)
  | .temporal _ _ | .temporal2 _ _ _ => .error "temporal operator inside next(…)"
  | raw => .ok raw

/-- The expression has a temporal operator. -/
partial def Raw.isTemporal : Raw → Bool
  | .temporal _ _ | .temporal2 _ _ _ => true
  | .not arg | .neg arg | .toint arg => arg.isTemporal
  | .bin _ l r | .mem l r => l.isTemporal || r.isTemporal
  | .ite c t e => c.isTemporal || t.isTemporal || e.isTemporal
  | .set elems => elems.any Raw.isTemporal
  | _ => false

/-- Add the words of `raw` to `acc`. -/
partial def Raw.words (acc : Array Nat) : Raw → Array Nat
  | .word w | .nextWord w => acc.push w
  | .not a | .neg a | .toint a | .temporal _ a => a.words acc
  | .bin _ l r | .mem l r | .temporal2 _ l r => r.words (l.words acc)
  | .ite c t e => e.words (t.words (c.words acc))
  | .set elems => elems.foldl (fun acc r => r.words acc) acc
  | _ => acc

/-- A declared type before symbolic constants have codes; a type of symbolic
constants lists their words. -/
inductive RawTy where
  | bool
  | integer
  | range (lo hi : Int)
  | ints (values : List Int)
  | symbols (words : List Nat)
  deriving Inhabited

structure RawAssign where
  kind : AssignKind
  var : Nat
  rhs : Raw

/-- A specification before `DEFINE`s are expanded: its logic (`Logic.none` for
`INVARSPEC`), its `NAME`, and its formula. -/
structure RawSpec where
  logic : Logic
  name : Option Nat
  raw : Raw

/-- The sections of a module before `DEFINE`s are expanded; names are words. `params` are the
formal parameters, `instances` the variables declared as module instances, each with its module
and actual parameters, and `constants` the words of `CONSTANTS`. -/
structure RawModule where
  params : Array Nat := #[]
  instances : Array (Nat × Nat × Array Raw) := #[]
  vars : Array (Nat × RawTy) := #[]
  ivars : Array (Nat × RawTy) := #[]
  constants : Array Nat := #[]
  defines : Array (Nat × Raw) := #[]
  assigns : Array RawAssign := #[]
  init : Array Raw := #[]
  invar : Array Raw := #[]
  trans : Array Raw := #[]
  fairness : Array Raw := #[]
  specs : Array RawSpec := #[]

/-! ## Lexing -/

/-- The tokens of an input: the kind of each, the number of the word or the
value of the number it is (`0` for a symbol), and the words by number. -/
structure Lexed where
  kinds : ByteArray
  values : Array Nat
  words : Array String

/-- The largest integer literal of NuSMV, 2³¹ − 1. -/
def maxInteger : Nat := 2147483647

/-- The tokens of a part of an input and the words met. `block` records a
comment `/-- … --/`, which may reach past the part. -/
structure LexPart where
  kinds : ByteArray
  values : Array Nat
  words : Interner
  block : Bool

/-- The tokens of the bytes of `b` from `start` to before `stop`, which
start and end between lines. `--` starts a comment that ends with the line,
and `/--` one that ends after the next `--/`. -/
partial def lexRange (b : ByteArray) (start stop : Nat) : Except String LexPart :=
  go start (ByteArray.emptyWithCapacity ((stop - start) / 4))
    (Array.emptyWithCapacity ((stop - start) / 4)) Interner.initial false
where
  scanLine (j : Nat) : Nat :=
    if j < b.size && byteAt b j != 10 then scanLine (j + 1) else j
  scanDigits (j : Nat) : Nat :=
    if isDigit (byteAt b j) then scanDigits (j + 1) else j
  /-- The end of a word from `j`: a word does not swallow `..`. -/
  scanWord (j : Nat) : Nat :=
    let c := byteAt b j
    if byteClass c == 2 && !(c == 46 && byteAt b (j + 1) == 46) then scanWord (j + 1) else j
  scanSpace (j : Nat) : Nat :=
    if byteClass (byteAt b j) == 1 then scanSpace (j + 1) else j
  number (i j : Nat) (n : Nat) : Nat :=
    if i < j then number (i + 1) j (10 * n + (byteAt b i - 48).toNat) else n
  /-- The position after the first end of a block comment (`--` and `/`)
  from `j`. -/
  scanBlock (j : Nat) : Option Nat :=
    if j + 2 < b.size then
      if byteAt b j == 45 && byteAt b (j + 1) == 45 && byteAt b (j + 2) == 47 then some (j + 3)
      else scanBlock (j + 1)
    else none
  go (i : Nat) (kinds : ByteArray) (values : Array Nat) (words : Interner) (block : Bool) :
      Except String LexPart :=
    if i ≥ stop then .ok ⟨kinds, values, words, block⟩
    else
      let c := byteAt b i
      -- Tested once, eagerly: tested twice lazily, the next byte would be
      -- read by a closure for every token, which holds `b` and so updates its
      -- reference count atomically in the parts lexed concurrently.
      let dash := byteAt b (i + 1) == 45
      if byteClass c == 1 then go (scanSpace (i + 1)) kinds values words block
      else if c == 45 && dash then go (scanLine i) kinds values words block
      else if c == 47 && dash && byteAt b (i + 2) == 45 then
        match scanBlock (i + 3) with
        | some j => go j kinds values words true
        | none => .error "a comment /-- is not closed by --/"
      else if isDigit c then
        let j := scanDigits i
        let n := number i j 0
        if n > maxInteger then
          .error s!"illegal integer {n}: NuSMV's integers are at most {maxInteger}"
        else go j (kinds.push kNum) (values.push n) words block
      else if isIdentStart c then
        let j := scanWord i
        let (n, words) := words.intern b i j
        go j (kinds.push kWord) (values.push n) words block
      else
        let k := symbolAt b i
        if k == kEnd then
          let shown :=
            (String.fromUTF8? (b.extract i (i + 4))).map (·.front) |>.getD (Char.ofNat c.toNat)
          .error s!"unexpected character '{shown}'"
        else go (i + (byteAt symbolSizes k.toNat).toNat) (kinds.push k) (values.push 0) words block

/-- The position after the first line break at or after `j`. -/
partial def lineEnd (b : ByteArray) (j : Nat) : Nat :=
  if j ≥ b.size then b.size else if byteAt b j == 10 then j + 1 else lineEnd b (j + 1)

/-- Inputs of at least this many bytes are lexed in parts, concurrently. -/
def partBytes : Nat := 1 <<< 21

/-- Split the input into tokens. An input of several megabytes is split
between lines into parts that are lexed concurrently; the words of the parts
are then numbered in the order in which the input first uses them, as when it
is lexed at once. A comment `/-- … --/` may reach from one part into later
ones, which then start inside it, so when a part meets one or a part fails,
the input is lexed again at once, which also gives the error message. -/
def lex (b : ByteArray) : Except String Lexed := do
  let parts := max 1 (min 16 (b.size / partBytes))
  let bounds := (List.range (parts + 1)).map fun k =>
    if k = 0 then 0 else if k = parts then b.size else lineEnd b (k * b.size / parts)
  let tasks := (bounds.zip bounds.tail).map fun (start, stop) =>
    Task.spawn fun _ => lexRange b start stop
  let whole := fun (_ : Unit) => (fun p => [p]) <$> lexRange b 0 b.size
  let results ← match tasks.mapM (·.get) with
    | .ok results => if parts > 1 && results.any (·.block) then whole () else pure results
    | .error message => if parts > 1 then whole () else throw message
  let some ⟨kinds, values, words, _⟩ := results.head? | throw "no input"
  let mut kinds := kinds
  let mut values := values
  let mut words := words
  -- Number the words of the other parts after those of the parts before.
  let mut remapped := #[]
  for ⟨partKinds, partValues, partWords, _⟩ in results.tail do
    let mut remap := Array.range knownWords.size
    for key in partWords.keys.extract knownWords.size partWords.keys.size do
      let (n, all) := words.intern key 0 key.size
      words := all
      remap := remap.push n
    let table := remap
    remapped := remapped.push (partKinds, Task.spawn fun _ =>
      partValues.mapIdx fun i v => if byteAt partKinds i == kWord then table.getD v 0 else v)
  for (partKinds, partValues) in remapped do
    kinds := kinds ++ partKinds
    values := values ++ partValues.get
  return { kinds, values, words := words.keys.map fun key => String.fromUTF8! key }

/-! ## Parsing -/

/-- The parser reads the tokens and keeps the position of the next one. -/
abbrev P := ReaderT Lexed (EStateM String Nat)

@[inline] def kind : P Kind := fun t pos =>
  .ok (if h : pos < t.kinds.size then t.kinds[pos] else kEnd) pos

/-- The number of the next token's word, or the value of its number. -/
@[inline] def value : P Nat := fun t pos => .ok (t.values.getD pos 0) pos

@[inline] def advance : P Unit := fun _ pos => .ok () (pos + 1)

/-- How a message shows the token at `pos`. -/
def describe (t : Lexed) (pos : Nat) : String :=
  let k := byteAt t.kinds pos
  if pos ≥ t.kinds.size then "end of file"
  else if k == kWord then s!"'{t.words.getD (t.values.getD pos 0) ""}'"
  else if k == kNum then s!"'{t.values.getD pos 0}'"
  else s!"'{symbolName k}'"

def fail {α : Type} (message : String) : P α := fun t pos =>
  .error s!"{message} at {describe t pos} (token {pos})" pos

@[inline] def isSym (k : Kind) : P Bool := do return (← kind) == k

@[inline] def isWord (w : Nat) : P Bool := do return (← kind) == kWord && (← value) == w

def expectSym (k : Kind) : P Unit := do
  if ← isSym k then advance else fail s!"expected '{symbolName k}'"

def expectWord (w : Nat) : P Unit := do
  if ← isWord w then advance else fail s!"expected '{knownWords[w]!}'"

/-- A name: a word that is not reserved. -/
def name : P Nat := do
  if (← kind) == kWord then
    let w ← value
    if isReserved w then fail "expected a name" else advance; return w
  else fail "expected a name"

/-- Is the next token the start of a section, or the end? -/
def atSection : P Bool := do
  let k ← kind
  return k == kEnd || (k == kWord && (← value) < sections.size)

/-- One or more items, separated by commas. -/
@[inline] def commas {α : Type} (item : P α) : P (Array α) := do
  let mut items := #[← item]
  while ← isSym kComma do
    advance
    items := items.push (← item)
  return items

/-- An integer literal, possibly with a sign. -/
def intLit : P Int := do
  let negative ← isSym kMinus
  if negative || (← isSym kPlus) then advance
  if (← kind) == kNum then
    let n ← value
    advance
    return if negative then -(n : Int) else n
  else fail "expected an integer"

/-- An infix operator: its precedence, higher binding tighter, and the
expression of its operands. -/
structure Infix where
  prec : Nat
  build : Raw → Raw → Raw

/-- `->` and `?:` group to the right, the other operators to the left. -/
def Infix.right (op : Infix) : Bool := op.prec == 1 || op.prec == 3

/-- The infix operators that are symbols, from `->` to `/` by precedence. `?`
and `..` are read apart (`exprRest`). -/
def symbolOps : List (String × Infix) := [
  ("->", ⟨1, .bin .implies⟩), ("<->", ⟨2, .bin .iff⟩), ("?", ⟨3, fun l _ => l⟩),
  ("|", ⟨4, .bin .or⟩), ("&", ⟨5, .bin .and⟩), ("=", ⟨7, .bin .eq⟩),
  ("!=", ⟨7, fun l r => .not (.bin .eq l r)⟩), ("<", ⟨7, .bin .lt⟩), ("<=", ⟨7, .bin .le⟩),
  (">", ⟨7, fun l r => .bin .lt r l⟩), (">=", ⟨7, fun l r => .bin .le r l⟩),
  ("..", ⟨10, fun l _ => l⟩), ("+", ⟨11, .bin .add⟩), ("-", ⟨11, .bin .sub⟩),
  ("*", ⟨12, .bin .mul⟩), ("/", ⟨12, .bin .div⟩)]

/-- The infix operators that are words, and `U` and `V`, which are operators
only in LTL. -/
def wordOps : List (String × Infix) := [
  ("xor", ⟨4, .bin .xor⟩), ("xnor", ⟨4, .bin .iff⟩), ("in", ⟨8, .mem⟩),
  ("union", ⟨9, fun l r => .set [l, r]⟩), ("mod", ⟨12, .bin .mod⟩)]

def ltlOps : List (String × Infix) := [
  ("U", ⟨6, .temporal2 .until⟩), ("V", ⟨6, .temporal2 .release⟩)]

/-- `ops` by the kind of their symbol. -/
def byKind (ops : List (String × Infix)) : Array (Option Infix) :=
  (Array.range (symbolNames.size + 3)).map fun k =>
    (ops.find? fun (s, _) => (sym s).toNat == k).map (·.2)

/-- `ops` by the number of their word. -/
def byWord (ops : List (String × Infix)) : Array (Option Infix) :=
  (Array.range knownWords.size).map fun w => (ops.find? fun (s, _) => wordId s == w).map (·.2)

def symbolInfixes : Array (Option Infix) := byKind symbolOps
def wordInfixes : Array (Option Infix) := byWord wordOps
def ltlInfixes : Array (Option Infix) := byWord (wordOps ++ ltlOps)

/-- The infix operator at a token of kind `k` and value `v`. -/
def infixAt (logic : Logic) (k : Kind) (v : Nat) : Option Infix :=
  if k != kWord then symbolInfixes.getD k.toNat none
  else (if logic == .ltl then ltlInfixes else wordInfixes).getD v none

/-- The precedence of the comparisons: `X`, `F`, and `G` apply to the
comparison after them, as in NuSMV's grammar. -/
def relationalPrec : Nat := 7

/-- The value of an integer literal, possibly negated, as the bounds of a
range are. -/
def Raw.intLit? : Raw → Option Int
  | .num n => some n
  | .neg (.num n) => some (-n)
  | _ => none

/-- The unary temporal operators of LTL. -/
def unaryTemporals : Array (Nat × Temporal) :=
  #[("X", .next), ("F", .eventually), ("G", .always)].map fun (s, t) => (wordId s, t)

/-- A function of expressions: the number of its word, its number of arguments
(`none`: any) and the expression of its arguments. -/
structure Function where
  word : Nat
  arity : Option Nat
  build : List Raw → Raw

def functions : Array Function := #[
  ⟨wordId "toint", some 1, fun args => match args with | [a] => .toint a | _ => .bool false⟩,
  ⟨wordId "abs", some 1, fun args => match args with
    | [a] => .ite (.bin .lt a (.num 0)) (.neg a) a | _ => .bool false⟩,
  ⟨wordId "max", some 2, fun args => match args with
    | [a, b] => .ite (.bin .lt a b) b a | _ => .bool false⟩,
  ⟨wordId "min", some 2, fun args => match args with
    | [a, b] => .ite (.bin .lt a b) a b | _ => .bool false⟩,
  ⟨wordId "count", none, fun args =>
    args.foldr (fun a rest => .bin .add (.ite a (.num 1) (.num 0)) rest) (.num 0)⟩]

mutual

/-- An expression whose binary operators bind at least as tightly as `min`. -/
partial def expr (logic : Logic) (min : Nat := 0) : P Raw := do
  exprRest logic min (← unary logic)

/-- The rest of an expression from `left` on, whose binary operators bind at
least as tightly as `min`. -/
partial def exprRest (logic : Logic) (min : Nat) (left : Raw) : P Raw := do
  let k ← kind
  let v ← value
  if logic == .ltl && k == kWord && (v == wS || v == wT) then
    fail "past-time LTL operators are not supported"
  let some op := infixAt logic k v | return left
  if op.prec < min then return left
  advance
  if k == kQuestion then
    let t ← expr logic
    expectSym kColon
    exprRest logic min (.ite left t (← expr logic op.prec))
  else if k == kDots then
    -- NuSMV's ranges in expressions are `integer .. integer`.
    let some lo := left.intLit? | fail "the bounds of a range a..b must be integer literals"
    let hi ← intLit
    if hi < lo then fail s!"empty range {lo}..{hi}"
    exprRest logic min (.range lo hi)
  else exprRest logic min (op.build left (← expr logic (if op.right then op.prec else op.prec + 1)))

partial def unary (logic : Logic) : P Raw := do
  let k ← kind
  if k == kBang then advance; return .not (← unary logic)
  if k == kMinus then advance; return .neg (← unary logic)
  if k == kWord then
    let w ← value
    if isReserved w then
      if let some (_, op) := unaryTemporals.find? fun (v, _) => v == w && logic == .ltl then
        advance
        return .temporal op (← expr logic relationalPrec)
      if logic == .ltl && wordId "Y" ≤ w && w ≤ wT then
        fail "past-time LTL operators are not supported"
      if wordId "EX" ≤ w && w ≤ wordId "ABG" then fail "CTL specifications are not supported"
      if wordId "X" ≤ w && w ≤ wT then fail "LTL operators are only allowed in LTLSPEC"
  primary logic

/-- The comma-separated items up to the closing symbol `close`, after the
opening one. -/
partial def items (logic : Logic) (close : Kind) : P (List Raw) := do
  let args ← commas (expr logic)
  expectSym close
  return args.toList

partial def primary (logic : Logic) : P Raw := do
  let k ← kind
  if k == kWord then
    let w ← value
    if !isReserved w then advance; return .word w
    keyword logic w
  else if k == kLParen then
    advance
    let r ← expr logic
    expectSym kRParen
    return r
  else if k == kLBrace then
    advance
    return .set (← items logic (sym "}"))
  else if k == kNum then
    let n ← value
    advance
    return .num n
  else if k == kPlus then
    -- NuSMV reads `+` before a number as part of the number.
    advance
    if (← kind) != kNum then fail "expected a number after unary +"
    primary logic
  else fail "expected an expression"

/-- An expression that starts with the reserved word `w`. -/
partial def keyword (logic : Logic) (w : Nat) : P Raw := do
  if w == wordId "TRUE" then advance; return .bool true
  if w == wordId "FALSE" then advance; return .bool false
  if w == wordId "next" then
    advance
    expectSym kLParen
    let r ← expr .none
    expectSym kRParen
    match r.shift with
    | .ok shifted => return shifted
    | .error message => fail message
  if w == wordId "case" then advance; return ← caseBranches logic
  if let some f := functions.find? (·.word == w) then
    advance
    expectSym kLParen
    let args ← items logic (sym ")")
    if let some n := f.arity then
      if args.length != n then
        fail s!"{knownWords[w]!} takes {if n == 1 then "one argument" else "two arguments"}"
    return f.build args
  fail "expected a name"

/-- The branches of `case … esac` after `case`. Without a final `TRUE`
condition, the remaining case has no value: the empty set. -/
partial def caseBranches (logic : Logic) : P Raw := do
  let mut branches := #[]
  repeat
    let cond ← expr logic
    expectSym kColon
    let value ← expr logic
    expectSym kSemi
    branches := branches.push (cond, value)
    if ← isWord wEsac then
      advance
      break
  let (cond, value) := branches.back!
  let last := match cond with
    | .bool true => value
    | _ => .ite cond value (.set [])
  return branches.pop.foldr (fun (c, t) e => .ite c t e) last

end

/-- An optional `NAME n :=` before a specification. -/
def specName : P (Option Nat) := do
  if ← isWord (wordId "NAME") then
    advance; let n ← name; expectSym (sym ":="); return some n
  else return none

/-- An optional `;` after a constraint or specification. -/
def optSemi : P Unit := do if ← isSym kSemi then advance

/-- A declared type. -/
partial def type_ : P RawTy := do
  if ← isWord (wordId "boolean") then advance; return .bool
  if ← isWord (wordId "integer") then advance; return .integer
  if ← isSym kLBrace then
    advance
    let mut ints : Array Int := #[]
    let mut syms : Array Nat := #[]
    repeat
      let k ← kind
      if k == kNum || k == kMinus || k == kPlus then ints := ints.push (← intLit)
      else if (← isWord (wordId "TRUE")) || (← isWord (wordId "FALSE")) then
        fail "an enumeration cannot contain TRUE or FALSE"
      else
        if k == kWord && ((← read).words.getD (← value) "").contains '.' then
          fail "a symbolic constant cannot contain '.'"
        syms := syms.push (← name)
      if ← isSym kComma then advance else break
    expectSym (sym "}")
    if !ints.isEmpty && !syms.isEmpty then
      fail "enumerations of both integers and symbolic constants are not supported"
    if syms.isEmpty then return .ints ints.toList else return .symbols syms.toList
  let k ← kind
  if k == kNum || k == kMinus || k == kPlus then
    let lo ← intLit
    expectSym kDots
    let hi ← intLit
    if hi < lo then fail s!"empty range type {lo}..{hi}"
    return .range lo hi
  if (← isWord (wordId "word")) || (← isWord (wordId "unsigned")) || (← isWord (wordId "signed"))
  then
    fail "word types are not supported"
  if ← isWord (wordId "array") then fail "arrays are not supported"
  fail "expected a type: boolean, integer, a range a..b, or an enumeration {…}"

/-- The head of an assignment, up to `:=`. -/
def assignHead : P (AssignKind × Nat) := do
  let wrapped (kind : AssignKind) : P (AssignKind × Nat) := do
    advance; expectSym kLParen; let v ← name; expectSym kRParen; return (kind, v)
  let head ←
    if ← isWord (wordId "init") then wrapped .init
    else if ← isWord (wordId "next") then wrapped .next
    else pure (AssignKind.invar, ← name)
  expectSym (sym ":=")
  return head

partial def section_ (m : RawModule) : P RawModule := do
  if (← kind) != kWord then fail "expected a section"
  let w ← value
  -- A constraint, and a specification of the logic `logic`.
  let one : P Raw := do advance; let r ← expr .none; optSemi; return r
  let spec (logic : Logic) : P RawModule := do
    advance
    let name ← specName
    let raw ← expr logic
    optSemi
    return { m with specs := m.specs.push { logic, name, raw } }
  if w == wordId "VAR" || w == wordId "IVAR" then
    advance
    let mut m := m
    while !(← atSection) do
      let n ← name
      expectSym kColon
      -- A name in place of a type is a module: `x : M(a, b)`.
      if w == wordId "VAR" && (← kind) == kWord && !isReserved (← value) then
        let mod ← name
        let mut args := []
        if ← isSym kLParen then
          advance
          if ← isSym kRParen then advance else args ← items .none (sym ")")
        expectSym kSemi
        m := { m with instances := m.instances.push (n, mod, args.toArray) }
        continue
      let t ← type_
      expectSym kSemi
      m := if w == wordId "IVAR" then { m with ivars := m.ivars.push (n, t) }
        else { m with vars := m.vars.push (n, t) }
    return m
  if w == wordId "CONSTANTS" then
    advance
    let cs ← commas name
    expectSym kSemi
    return { m with constants := m.constants ++ cs }
  if w == wordId "DEFINE" then
    advance
    let mut m := m
    while !(← atSection) do
      let n ← name
      expectSym (sym ":=")
      let r ← expr .none
      expectSym kSemi
      m := { m with defines := m.defines.push (n, r) }
    return m
  if w == wordId "ASSIGN" then
    advance
    let mut m := m
    while !(← atSection) do
      let (kind, var) ← assignHead
      let rhs ← expr .none
      expectSym kSemi
      m := { m with assigns := m.assigns.push { kind, var, rhs } }
    return m
  if w == wordId "INIT" then return { m with init := m.init.push (← one) }
  if w == wordId "INVAR" then return { m with invar := m.invar.push (← one) }
  if w == wordId "TRANS" then return { m with trans := m.trans.push (← one) }
  if w == wordId "FAIRNESS" || w == wordId "JUSTICE" then
    return { m with fairness := m.fairness.push (← one) }
  if w == wordId "INVARSPEC" then return ← spec .none
  if w == wordId "LTLSPEC" then return ← spec .ltl
  if w == wordId "SPEC" || w == wordId "CTLSPEC" then fail "CTL specifications are not supported"
  fail s!"unsupported section {(← read).words.getD w ""}"

/-- The modules of a file, each with the word of its name. -/
partial def modules : P (Array (Nat × RawModule)) := do
  let mut ms := #[]
  repeat
    expectWord (wordId "MODULE")
    let n ← name
    let mut m : RawModule := {}
    if ← isSym kLParen then
      advance
      if !(← isSym kRParen) then m := { m with params := ← commas name }
      expectSym kRParen
    while (← kind) != kEnd && !(← isWord (wordId "MODULE")) do
      m ← section_ m
    ms := ms.push (n, m)
    if (← kind) == kEnd then break
  return ms

end Parser
end Smv
end MCHammer
