import VLLoopBook

/-!
The same two uniform programs are fixed before x is chosen. The signed
change of the original row and the moved row is literally Zhat on the
named slots. All other columns vanish. This yields a precise equality,
including the forced return price, for the original Joint type.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Shores (span)
open PNP

def Forward (f : Word → Word) :=
  ∀ x a w, H x a w ↔ Prow x (f (pair x a)) w

def Reads (f : Word → Word) (x : Word) (Z : Replay.Square (3*span x)) :=
  ∀ a w : Word, a.length=span x → w.length=span x →
    Z (name x a) (name x w) =
      indicator (Prow x a w) - indicator (Prow x (f (pair x a)) w)

theorem read_run {f : Word → Word} (ok : Forward f) (x : Word) :
    Reads f x (matrix x) := by
  intro a w ha hw
  rw [named_difference ha hw,at_change,← delta]
  exact congrArg (fun p => indicator (Prow x a w) - indicator p) (propext (ok x a w))

/-- Even without assuming an implementation of the row permutation,
there is a uniform cellwise move yielding the identical change. -/
theorem read_turn (x a w : Word) (ha : a.length=span x) (hw : w.length=span x) :
    matrix x (name x a) (name x w) =
      indicator (Prow x a w) - indicator (Prow x (turn x a w) w) := by
  rw [named_difference ha hw,at_change,← delta]
  exact congrArg (fun p => indicator (Prow x a w) - indicator p) (propext (cell x a w))

theorem source (s : Weaving.Supply) :
    ∃ f ∈ FP, ∃ g ∈ FP, Forward f ∧
    (∀ x a, g (pair x (f (pair x a))) = a ∧ f (pair x (g (pair x a))) = a) ∧
    ∀ x : Word, ∃ u : ArithmeticTransfer.Joint s (span x),
       u.run.F = 0 ∧ u.run.Zhat = matrix x ∧ Reads f x u.run.Zhat ∧
       ∀ q, u.precise q ∧ u.first.price q=q*(2^(3*span x)-count x) ∧
       u.second.price q=q*count x ∧ u.charge q=q*2^(3*span x) ∧
       (3*span x+1 ≤ q → ∀ v : ArithmeticTransfer.Joint s (span x),
         v.precise q → v.first.price q ≤ u.first.price q → u.second.price q ≤ v.second.price q) := by
  have implements : Uniform := by
    by_contra no
    exact (ArithmeticTransfer.source_iff_no_supply.mp (bridge.2.2.mpr no)) ⟨s⟩
  obtain ⟨f,hf,g,hg,correct⟩ := implements
  have ok : Forward f := by
    intro x a w
    rw [(correct _ _).1,row]
  refine ⟨f,hf,g,hg,ok,fun x a => ?_,fun x => ?_⟩
  · rw [(correct _ _).2,(correct _ _).1,(correct _ _).1,(correct _ _).2,
      Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  obtain ⟨b,F,Z,_,_,_,_,charges⟩ := book x
  let u := LapPrice.joint s b
  refine ⟨u,F,Z,?_,fun q => ?_⟩
  · change Reads _ _ b.run.Zhat
    rw [Z];exact read_run ok _
  obtain ⟨p,l,r,total⟩ := charges q
  refine ⟨p,l,r,total,fun hq v hv le => ?_⟩
  have lo := Window.joint v hq hv
  have sum : u.first.price q + u.second.price q = q*2^(3*span x) := total
  unfold ArithmeticTransfer.Joint.charge at lo
  omega

theorem summary :
    NPComplete challenge ∧ simple ∈ P ∧
    (∀ x a w, H x a w ↔ Prow x (turn x a w) w) ∧
    (∀ x a, H x a = Prow x (perm x a)) ∧
    (∀ x a, Thread.candidate x a → ∃ n : ℕ, (perm x)^[n] a = root x) ∧
    (AtRoot ↔ P=NP) ∧ (Uniform ↔ P=NP) ∧
    (ArithmeticTransfer.SourceTransfer ↔ ¬Uniform) :=
  ⟨complete,P_simple,cell,row,fun _ _ h => reaches_root h,bridge.1,uniform_iff,bridge.2.2⟩

end
end VerifierLift.Loop
