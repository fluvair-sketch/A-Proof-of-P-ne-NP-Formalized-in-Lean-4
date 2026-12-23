import SlimExponent
import RoundHeight

/-! Changing the cubic allowance to an arbitrary integer exponent
does not change the machine, time word, or checking relation. -/
namespace KnotRoundTrip.Next.Shore.Level
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Slim (openAt transfers scale)
open PNPBlueprint.ClockDescent.BinaryClock (log_poly_eventually_linear)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n w u H r c k d j B : ℕ} {M : TM 1} {z : Bits}

def listed (D : TMDesc) (C : RawCircuit) :=
  ∀ y : Bits, y.length=trialBitLength 2 (wires D) →
    clears D (wires D) (deadline D) (checkpoint D) (nativeTrialDecodeState D) C y

theorem parses (s : Starts D) (B : ℕ) :
    short D∈series B ↔ ∃ C : RawCircuit, C.encode.length≤(N D)^B ∧ listed D C := by
  constructor
  · rintro ⟨_,c,l,r⟩
    obtain ⟨C,rfl⟩ := extracted D c r
    rw [Polynomial.eval_pow,Polynomial.eval_X] at l
    refine ⟨C,l,fun y v => ?_⟩
    have q := r y (v.trans (shape D).symm)
    rw [checker s C] at q
    exact (List.cons.inj q).1
  rintro ⟨C,l,f⟩
  refine ⟨valid_packet _,_,by rw [Polynomial.eval_pow,Polynomial.eval_X];exact l,fun y v => ?_⟩
  rw [checker s C]
  exact congrArg (fun x => [x]) (f y (v.trans (shape _)))

theorem safe {C : RawCircuit} (g : listed D C)
    {f : Cfg 1 D.toTM.Q} (p : D.toTM.reachesIn H (checkpoint D) f)
    (v : H≤deadline D) (stop : D.toTM.halted f) : f.output.cells 1≠Γ.one := by
  refine boundedRawTrial_rejects_of_state_and_width _ _ _ (N D+1) (deadline D) H (wires D)
    (invariantOfCode (k:=2) D (wires D) C) (nativeTrialDecodeState D)
    (fun q : D.toTM.Q => q.val) ?_ ?_ (time_fits _) (by decide) ?_ (heads_fit _) p v stop g
  · intro z
    rw [nativeTrialDecodeState,dite_eq_left z.isLt];exact congrArg some (Fin.ext rfl)
  · intro z
    exact (Nat.le_of_lt_succ z.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (state_fits D))
  unfold N short;rw [pair_length];omega

def shortEnough (D : TMDesc) (H B u : ℕ) :=
  D.w<u ∧ N D+1+H<2^u ∧ u+1≤wires D ∧
  Coast.Table.price (Coast.Native.width (wires D)) (Slim.count (wires D) u H)≤(N D)^B

theorem opposite (s : Starts D) {y : Bool}
    (p : transfers D.toTM (short D) H y) (room : shortEnough D H B u) :
    short D∈series B ↔ y≠true := by
  obtain ⟨f,r,done,e⟩ := p
  rw [Slim.virtual] at r
  obtain ⟨q,b,l,c⟩ := room
  have h : H≤deadline D := by
    have k : u≤2*N D+2 := by unfold wires at l;omega
    exact le_trans (le_trans (Nat.le_add_left _ _) b.le) (Nat.pow_le_pow_right (by decide) k)
  rw [parses s]
  constructor
  · rintro ⟨C,_,t⟩ a
    exact safe t r h done (e.mp a)
  intro no
  have neg : Negative D (wires D) (deadline D) (checkpoint D) :=
    ⟨state_fits D,⟨N D+1,heads_fit D,time_fits D⟩,H,f,r,done,mt e.mpr no⟩
  obtain ⟨C,g,_,a⟩ := Slim.upper (P:=Slim.literal D) neg q (heads_fit D) b l r done h
  exact ⟨C,a.trans c,fun _ _ => g.2 _⟩

end
end KnotRoundTrip.Next.Shore.Level
