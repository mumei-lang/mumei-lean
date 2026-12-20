import Std

/-!
# Exact single-step replay for a finite instruction profile

`finiteSimple64` is a model, not a native ISA profile. Words and the
instruction counter wrap at 64 bits; the counter advances by one per step.
Only `cmpZero` updates the zero flag.
-/

namespace MumeiLean.ExactStepModel

inductive TargetProfile where
  | finiteSimple64
  deriving DecidableEq, Repr

def targetProfile : TargetProfile := .finiteSimple64

inductive ObservationGranularity where
  | registersZeroFlagAndPc
  deriving DecidableEq, Repr

def observationGranularity : ObservationGranularity := .registersZeroFlagAndPc

inductive StepExactness where
  | exact
  | unsupported
  deriving DecidableEq, Repr

inductive Reg where
  | r0 | r1
  deriving DecidableEq, Repr

inductive Instr where
  | addImm (dst : Reg) (imm : Int)
  | movReg (dst src : Reg)
  | cmpZero (src : Reg)
  | chooseNonDet (dst : Reg)
  | unsupported (opcode : String)
  deriving DecidableEq, Repr

def stepExactness : Instr → StepExactness
  | .addImm .. | .movReg .. | .cmpZero .. | .chooseNonDet .. => .exact
  | .unsupported .. => .unsupported

abbrev Word := BitVec 64

-- Use the core modulo bound to keep the model independent of propositional extensionality.
private def wrapWord (n : Nat) : Word :=
  BitVec.ofNatLt (n % 2^64) (Nat.mod_lt _ (by decide))

private def addImmediate (word : Word) (imm : Int) : Word :=
  wrapWord ((Int.ofNat word.toNat + imm) % Int.ofNat (2^64)).toNat

private def nextPc (pc : Word) : Word :=
  wrapWord (pc.toNat + 1)

/-- The replay input is the chosen word itself, so every legal choice can be replayed. -/
abbrev Oracle := Word

structure State where
  r0 : Word
  r1 : Word
  zero : Bool
  pc : Word
  deriving DecidableEq, Repr

def State.readReg (s : State) : Reg → Word
  | .r0 => s.r0
  | .r1 => s.r1

def State.writeReg (s : State) (dst : Reg) (value : Word) : State :=
  match dst with
  | .r0 => { s with r0 := value }
  | .r1 => { s with r1 := value }

structure Observation where
  registers : Word × Word
  zero : Bool
  pc : Word
  deriving DecidableEq, Repr

def observe (granularity : ObservationGranularity) (s : State) : Observation :=
  match granularity with
  | .registersZeroFlagAndPc => ⟨(s.r0, s.r1), s.zero, s.pc⟩

inductive RelStep (s : State) : Instr → State → Prop where
  | addImm (dst : Reg) (imm : Int) :
      RelStep s (.addImm dst imm)
        { s.writeReg dst (addImmediate (s.readReg dst) imm) with pc := nextPc s.pc }
  | movReg (dst src : Reg) :
      RelStep s (.movReg dst src) { s.writeReg dst (s.readReg src) with pc := nextPc s.pc }
  | cmpZero (src : Reg) :
      RelStep s (.cmpZero src) { s with zero := (s.readReg src).toNat == 0, pc := nextPc s.pc }
  | chooseNonDet (dst : Reg) (value : Word) :
      RelStep s (.chooseNonDet dst) { s.writeReg dst value with pc := nextPc s.pc }

def execStep (o : Oracle) (s : State) : Instr → Option State
  | .addImm dst imm =>
      some { s.writeReg dst (addImmediate (s.readReg dst) imm) with pc := nextPc s.pc }
  | .movReg dst src => some { s.writeReg dst (s.readReg src) with pc := nextPc s.pc }
  | .cmpZero src => some { s with zero := (s.readReg src).toNat == 0, pc := nextPc s.pc }
  | .chooseNonDet dst => some { s.writeReg dst o with pc := nextPc s.pc }
  | .unsupported _ => none

theorem exec_implies_rel {o : Oracle} {s s' : State} {i : Instr}
    (h : execStep o s i = some s') : RelStep s i s' := by
  cases i with
  | addImm dst imm =>
      cases h
      exact .addImm dst imm
  | movReg dst src =>
      cases h
      exact .movReg dst src
  | cmpZero src =>
      cases h
      exact .cmpZero src
  | chooseNonDet dst =>
      cases h
      exact .chooseNonDet dst o
  | unsupported opcode => cases h

theorem rel_implies_replay {s s' : State} {i : Instr}
    (h : RelStep s i s') : ∃ o : Oracle, execStep o s i = some s' := by
  cases h with
  | addImm _ _ => exact ⟨wrapWord 0, rfl⟩
  | movReg _ _ => exact ⟨wrapWord 0, rfl⟩
  | cmpZero _ => exact ⟨wrapWord 0, rfl⟩
  | chooseNonDet _ value => exact ⟨value, rfl⟩

theorem unsupported_not_exact (op : String) (o : Oracle) (s s' : State) :
    stepExactness (.unsupported op) ≠ .exact ∧
      execStep o s (.unsupported op) = none ∧ ¬ RelStep s (.unsupported op) s' := by
  exact ⟨fun h => StepExactness.noConfusion h, rfl, fun h => nomatch h⟩

theorem observe_agrees_under_replay {s s' : State} {i : Instr}
    (h : RelStep s i s') :
    ∃ o : Oracle, (execStep o s i).map (observe observationGranularity) =
      some (observe observationGranularity s') := by
  obtain ⟨o, replay⟩ := rel_implies_replay h
  exact ⟨o, congrArg (Option.map (observe observationGranularity)) replay⟩

end MumeiLean.ExactStepModel
