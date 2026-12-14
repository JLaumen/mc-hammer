import MCHammer.ModelCheck

/-!
# A FIFO in one memory word

A FIFO of `entries` words of `width` bits, kept in one word of `entries * width` bits that a push
writes by masks shifted to the write pointer and the front reads shifted from the read pointer.
When every pushed word is divisible by 3, so is the front of a non-empty FIFO, and once the pushes
stop, infinitely many pops empty the FIFO for good. `overfull`, whose full check is off by one,
takes a push beyond the capacity. Change `entries` (at most 127) and `width` to scale it.
-/

open MCHammer

namespace MCHammer.Examples.Fifo

local notation "entries" => 8
local notation "width" => 8

structure State where
  mem : BitVec (entries * width)
  wptr : BitVec 8
  rptr : BitVec 8
  count : BitVec 8

structure Input where
  push : Bool
  pop : Bool
  data : BitVec width

/-- The position of entry `p` in the memory word, as a shift amount. -/
def offset (p : BitVec 8) : BitVec (entries * width) :=
  p.zeroExtend (entries * width) * BitVec.ofNat _ width

/-- The pointer after `p`, round the ring. -/
def succ (p : BitVec 8) : BitVec 8 := if p == entries - 1 then 0 else p + 1

/-- A cycle of a FIFO that takes pushes while it holds fewer than `cap` words. -/
def step (cap : BitVec 8) (s : State) (i : Input) : State :=
  let push := i.push && s.count != cap
  let pop := i.pop && s.count != 0
  let mask := (BitVec.allOnes width).zeroExtend (entries * width) <<< offset s.wptr
  let mem := (s.mem &&& ~~~mask) ||| (i.data.zeroExtend (entries * width) <<< offset s.wptr)
  { mem := if push then mem else s.mem
    wptr := if push then succ s.wptr else s.wptr
    rptr := if pop then succ s.rptr else s.rptr
    count := (s.count + if push then 1 else 0) - if pop then 1 else 0 }

def fifo : Machine State Input := ⟨⟨0, 0, 0, 0⟩, step entries⟩

def overfull : Machine State Input := ⟨⟨0, 0, 0, 0⟩, step (entries + 1)⟩

/-- The word a pop would return. -/
def front (s : State) : BitVec width := (s.mem >>> offset s.rptr).truncate width

theorem front_div3 : fifo.AlwaysUnder (fun _ i => i.push = true → i.data % 3 = 0)
    fun s _ => s.count ≠ 0 → front s % 3 = 0 := by
  mc_hammer [offset, succ, front]

open Machine.Ltl in
theorem drains : fifo.Satisfies (implies (eventually (always (atom fun _ i => i.push = false)))
    (implies (always (eventually (atom fun _ i => i.pop = true)))
      (eventually (always (atom fun s _ => s.count = 0))))) := by
  mc_hammer [offset, succ]

open Machine.Ltl in
theorem overfull_count : overfull.Violates (always (atom fun s _ => s.count ≤ entries)) := by
  mc_hammer [offset, succ]

end MCHammer.Examples.Fifo

#print axioms MCHammer.Examples.Fifo.front_div3
#print axioms MCHammer.Examples.Fifo.drains
#print axioms MCHammer.Examples.Fifo.overfull_count
