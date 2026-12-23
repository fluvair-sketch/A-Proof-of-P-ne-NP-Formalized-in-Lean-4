import VLLoopEndpoint

/-!
Do not normalize F to zero. The original history is the full wrapped
table and the replacement is the full closed table. Both are zero off
the fixed public tickets. This has exactly the same expenditures as
the normalized book; no row-by-row choice of a new replacement.
-/
namespace VerifierLift.Loop
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip PNP
open Shores (span)
open Source (Word)
variable {x a w : Word}

def inside (x : Word) (i : SlotX x) := ∃ a : Word, a.length=span x ∧ name x a=i

def decode (x : Word) (i : SlotX x) :=
  BarrierRoundTrip.Positive.Lap.mid x (BarrierRoundTrip.Positive.Lap.word i)

theorem recorded (h : a.length=span x) : inside x (name x a) :=
  ⟨_,h,rfl⟩

theorem undo (h : a.length=span x) : decode x (name x a) = a := by
  rw [decode,named h]
  exact (BarrierRoundTrip.Positive.Lap.recover h).2

def square (x : Word) (V : Word → Word → Prop) : Replay.Square (3*span x) :=
  Matrix.of fun i j => if inside x i ∧ inside x j then
    indicator (V (decode x i) (decode x j)) else 0

theorem on_pair (V : Word → Word → Prop) (ha : a.length=span x) (hw : w.length=span x) :
    square x V (name x a) (name x w) = indicator (V a w) := by
  simp only [square,Matrix.of_apply,ite_eq_left (And.intro (recorded ha) (recorded hw)),
    undo ha,undo hw]

theorem support {i : SlotX x} (h : i ∈ active x) : inside x i := by
  obtain ⟨u,ok,eq⟩ := Finset.mem_image.mp h
  exact ⟨u,(real_mem.mp ok).1.1,eq⟩

theorem raw_sub (x : Word) : square x (Prow x) - square x (H x) = matrix x := by
  ext i j
  rw [Matrix.sub_apply]
  by_cases both : inside x i ∧ inside x j
  · obtain ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩ := both
    rw [on_pair _ ha hb,on_pair _ ha hb,named_difference ha hb,at_change,delta]
  · rw [square,square,Matrix.of_apply,Matrix.of_apply,ite_eq_right both,ite_eq_right both,sub_zero]
    by_cases col : j ∈ active x
    · have outside : ¬inside x i := fun h => both ⟨h,support col⟩
      have neq : i ≠ j := fun e => outside (e.symm ▸ support col)
      have r : i ≠ name x (root x) := fun e => outside (e.symm ▸ recorded (base x).1)
      simp [matrix,col,r,neq]
    exact (inactive_col col i).symm

def rawRun (x : Word) : Replay.Run (3*span x) where
  replay := ⟨1,fun _ => square x (H x)⟩
  fast := ⟨1,fun _ => square x (Prow x)⟩

theorem originals (x : Word) :
    (rawRun x).F = square x (H x) ∧ (rawRun x).Zhat = square x (Prow x) := by
  constructor
  · change (∑ _ : Fin 1, square x (H x)) = _
    rw [Fin.sum_univ_one]
  · change (∑ _ : Fin 1, square x (Prow x)) = _
    rw [Fin.sum_univ_one]

theorem histories (x : Word) :
    ∃ u : Replay.Book (3*span x), u.run = rawRun x ∧
      u.run.F = square x (H x) ∧ u.run.Zhat = square x (Prow x) ∧
      u.first.G=0 ∧ u.second.G=0 ∧ u.first.L=0 ∧ u.second.L=0 ∧
      ∀ q, Replay.Accurate u q ∧ u.first.price q=q*(2^(3*span x)-count x) ∧
        u.second.price q=q*count x ∧ u.total q=q*2^(3*span x) := by
  obtain ⟨p,f,z,a,b,c,d,all⟩ := book x
  have right : (rawRun x).Zhat - (rawRun x).F = p.run.Zhat - p.run.F := by
    rw [(originals x).1,(originals x).2,f,z,sub_zero,raw_sub]
  have left : (rawRun x).Z - (rawRun x).Zhat = p.run.Z-p.run.Zhat := by
    have t := Replay.diagonal (rawRun x)
    rw [right] at t
    exact add_right_cancel (t.trans (Replay.diagonal p.run).symm)
  exact ⟨⟨rawRun x,LapPrice.move left p.first,LapPrice.move right p.second⟩,
    rfl,(originals _).1,(originals _).2,a,b,c,d,all⟩

theorem compiler (s : Weaving.Supply) :
    ∃ f ∈ FP, ∃ g ∈ FP, (∀ x a, f (pair x a)=perm x a ∧ g (pair x a)=(perm x).symm a) ∧
    ∀ x : Word, ∃ u : ArithmeticTransfer.Joint s (span x),
      u.run.F = square x (fun a => Prow x (f (pair x a))) ∧
      u.run.Zhat = square x (Prow x) ∧
      u.run.Zhat - u.run.F = matrix x ∧
      u.first.G=0 ∧ u.second.G=0 ∧ u.first.L=0 ∧ u.second.L=0 ∧
      ∀ q, u.precise q ∧ u.first.price q=q*(2^(3*span x)-count x) ∧
        u.second.price q=q*count x ∧ u.charge q=q*2^(3*span x) ∧
        (3*span x+1 ≤ q → ∀ v : ArithmeticTransfer.Joint s (span x),
          v.precise q → u.charge q ≤ v.charge q) := by
  have impl : Uniform := by
    by_contra miss
    exact (ArithmeticTransfer.source_iff_no_supply.mp (bridge.2.2.mpr miss)) ⟨s⟩
  obtain ⟨f,hf,g,hg,ok⟩ := impl
  refine ⟨f,hf,g,hg,ok,fun x => ?_⟩
  have e : H x = fun a => Prow x (f (pair x a)) := by
    funext a
    rw [(ok _ _).1,row]
  obtain ⟨p,_,F,Z,a,b,c,d,charges⟩ := histories x
  have diff : p.run.Zhat - p.run.F = matrix x := by rw [F,Z,raw_sub]
  refine ⟨LapPrice.joint s p,F.trans (congrArg (square x) e),Z,diff,a,b,c,d,fun q => ?_⟩
  obtain ⟨precise,l,r,total⟩ := charges q
  exact ⟨precise,l,r,total,fun hq v good => total.trans_le (Window.joint v hq good)⟩

end
end VerifierLift.Loop
