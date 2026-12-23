import ExpoReady
import Complexitylib.Models.TuringMachine.Registers.Emit
import Complexitylib.Models.TuringMachine.Composition.PairWithInput
import Complexitylib.Models.TuringMachine.Composition

/-! An ordinary, explicit length expander. The eight-work-tape
doubling machine feeds the stock doubled-unary emitter. No random
access to an unprinted padded input is used. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open scoped Classical
noncomputable section
abbrev Word := List Bool
variable {n m k j b K d : ℕ}

def fresh : TM 8 where
  Q := Unit
  qstart := ()
  qhalt := ()
  δ := fun _ _ _ _ => ((),fun _ => .blank,.blank,.right,fun _ => .right,.right)
  δ_right_of_start := fun _ _ _ _ => ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

def printClock := seqTM fresh (seqTM Expo.machine (emitUnaryTM 6))
def span (n : ℕ) := 9*(2^n+n+1)
def noise (x : Word) := List.replicate (2*2^x.length) true
def base : Expo.Frame :=
  ⟨fun _ => regTape 0,regTape 0,fun _ => by decide,by decide⟩
theorem origin : transitionTape (Tape.init [])=regTape 0 :=
  TM.Tape.init_move_right_eq_regT_zero
theorem output : OutAcc [] (regTape 0) := by
  rw [←origin]; exact outAcc_nil_init

theorem boundary (x : Word) :
    let c := fresh.initCfg x
    Cfg.mk Expo.machine.qstart (transitionInput c.input)
      (fun i => transitionTape (c.work i)) (transitionTape c.output)=
    Expo.line base x .seed 1 0 := by
  have full : (fun i => transitionTape ((fresh.initCfg x).work i))=
      Expo.assign base.work (regTape 0) (regTape 0) := by
    funext i
    change transitionTape (Tape.init [])=_
    simp [origin,Expo.assign,base]
  dsimp only
  rw [full]
  change Cfg.mk Expo.machine.qstart _ _ (transitionTape (Tape.init []))=_
  rw [origin];rfl

theorem emitted (x : Word) :
    let c := Expo.line base x .done 1 (2^x.length)
    let M := emitUnaryTM (n:=8) 6
    ∃ z t, t≤3*2^x.length+3 ∧
      M.reachesIn t ⟨M.qstart,transitionInput c.input,fun i => transitionTape (c.work i),
        transitionTape c.output⟩ z ∧ M.halted z ∧ z.output.HasOutput (noise x) := by
  let work := Expo.assign base.work (regTape 0) (regTape (2^x.length))
  have p (j) : Parked (work j) := by
    unfold work Expo.assign base
    split_ifs <;> exact parked_regTape _
  have q : IsReg (2^x.length) (work 6) := by simp [work,Expo.assign,reg_regT]
  have h : Parked (Expo.input x 1) := ⟨le_rfl, Tape.init_ofBool_cells_ne_start _⟩
  have i := emitUnaryTM_hoareTime 6 (2^x.length) (Expo.input x 1) work []
    h (fun a _ => p a) q
  obtain ⟨z,t,l,u,g,_,_,out⟩ := i _ _ _ ⟨rfl,rfl,output⟩
  have eq : (fun i => transitionTape (work i))=work := by
    funext j
    exact transitionTape_eq_self ((p _).2 _ (p _).1)
  refine ⟨z,t,l,?_,g,out.hasOutput⟩
  change (emitUnaryTM (n:=8) 6).reachesIn t
    ⟨_,transitionInput (Expo.input x 1),fun i => transitionTape (work i),
      transitionTape (regTape 0)⟩ z
  rw [eq,transitionTape_eq_self (by decide : (regTape 0).read≠Γ.start),
    transitionInput_eq_self (Expo.clean _ 0)]
  exact u

theorem executes : printClock.ComputesInTime noise span := by
  intro x
  obtain ⟨c,t,l,u,g,z⟩ := emitted x
  let B := emitUnaryTM (n:=8) 6
  have h := seqTM_reachesIn_of_reachesIn Expo.machine B (Expo.count base x) rfl u
  rw [←boundary x] at h
  have init : fresh.reachesIn 0 (fresh.initCfg x) (fresh.initCfg x) := .zero
  have a := seqTM_reachesIn_of_reachesIn fresh (seqTM Expo.machine B) init rfl h
  have h₁ := (phase2Wrap_halted_iff Expo.machine B c).2 g
  have h₂ := (phase2Wrap_halted_iff fresh (seqTM Expo.machine B) _).2 h₁
  refine ⟨_,_,?_,a,h₂,z⟩
  have := Expo.bound x.length
  have pos := Nat.two_pow_pos x.length
  unfold span;omega

end
end KnotRoundTrip.Next.Shore.Stretch
