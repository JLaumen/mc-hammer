import MCHammer.ModelCheck

/-!
# A register file and an ALU

Sixteen registers of `width` bits; each cycle an instruction reads two of them and writes the result
of an operation (add, subtract, multiply, shifts, and, xor, an immediate) to a third. Register 0
is hardwired to zero, so it stays zero. Change `width` to scale it.
-/

open MCHammer

namespace MCHammer.Examples.RegFile

local notation "width" => 8

structure Regs where
  r0 : BitVec width
  r1 : BitVec width
  r2 : BitVec width
  r3 : BitVec width
  r4 : BitVec width
  r5 : BitVec width
  r6 : BitVec width
  r7 : BitVec width
  r8 : BitVec width
  r9 : BitVec width
  r10 : BitVec width
  r11 : BitVec width
  r12 : BitVec width
  r13 : BitVec width
  r14 : BitVec width
  r15 : BitVec width

/-- An instruction: the operation, the destination, the two sources, an immediate. -/
structure Instr where
  op : BitVec 3
  rd : BitVec 4
  rs1 : BitVec 4
  rs2 : BitVec 4
  imm : BitVec width

def Regs.read (s : Regs) (k : BitVec 4) : BitVec width :=
  if k == 0 then s.r0 else if k == 1 then s.r1 else if k == 2 then s.r2 else if k == 3 then s.r3
  else if k == 4 then s.r4 else if k == 5 then s.r5 else if k == 6 then s.r6
  else if k == 7 then s.r7 else if k == 8 then s.r8 else if k == 9 then s.r9
  else if k == 10 then s.r10 else if k == 11 then s.r11 else if k == 12 then s.r12
  else if k == 13 then s.r13 else if k == 14 then s.r14 else s.r15

/-- Write `v` to register `k`; a write to register 0 is dropped. -/
def Regs.write (s : Regs) (k : BitVec 4) (v : BitVec width) : Regs :=
  { s with
    r1 := if k == 1 then v else s.r1
    r2 := if k == 2 then v else s.r2
    r3 := if k == 3 then v else s.r3
    r4 := if k == 4 then v else s.r4
    r5 := if k == 5 then v else s.r5
    r6 := if k == 6 then v else s.r6
    r7 := if k == 7 then v else s.r7
    r8 := if k == 8 then v else s.r8
    r9 := if k == 9 then v else s.r9
    r10 := if k == 10 then v else s.r10
    r11 := if k == 11 then v else s.r11
    r12 := if k == 12 then v else s.r12
    r13 := if k == 13 then v else s.r13
    r14 := if k == 14 then v else s.r14
    r15 := if k == 15 then v else s.r15 }

def alu (op : BitVec 3) (a b imm : BitVec width) : BitVec width :=
  if op == 0 then a + b else if op == 1 then a - b else if op == 2 then a * b
  else if op == 3 then a <<< b else if op == 4 then a >>> b else if op == 5 then a &&& b
  else if op == 6 then a ^^^ b else imm

def step (s : Regs) (i : Instr) : Regs :=
  s.write i.rd (alu i.op (s.read i.rs1) (s.read i.rs2) i.imm)

def regFile : Machine Regs Instr := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, step⟩

theorem r0_zero : regFile.Always fun s _ => s.r0 = 0 := by
  mc_hammer [Regs.read, Regs.write, alu]

end MCHammer.Examples.RegFile

#print axioms MCHammer.Examples.RegFile.r0_zero
