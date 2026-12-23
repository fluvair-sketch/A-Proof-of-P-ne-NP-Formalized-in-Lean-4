import FWQuantProject
import FWQuantLift
import FWQuantBook

/-! Isolate any chosen nontrivial even difference in the second kernel.
    The first signal determines both desired parity bits. -/
namespace FinalWeave.QuantIsolate
open PNP.Replay (Slot Book Run Accurate)
open Paid (Vec signal)
open Mask (mass F)
open StopParity (part)
open QuantProject (proj)
open scoped Classical
noncomputable section
variable {E : ℕ} {S U V : Finset (Slot E)} {v : Vec E} {i j : Slot E}

def bad (S U : Finset (Slot E)) (v : Vec E) :=
  mass v=0 ∧ (part S v≠0 ∨ part U v≠0)

def isolates (w : Book E) (S U : Finset (Slot E)) (v : Vec E) :=
  (∀ x, signal w.first x=0 → part S x=0 ∧ part U x=0) ∧
  (∀ x, mass x=0 → (signal w.second x=0 ↔ x=0 ∨ x=v))

private theorem off_one {x y : Vec E} (j : Slot E)
    (same : ∀ i, i≠j → x i=y i) (even : mass x=mass y) : x=y := by
  have sub : ∑ i∈Finset.univ.erase j, x i=∑ i∈Finset.univ.erase j, y i :=
    Finset.sum_congr rfl fun i h => same _ (Finset.mem_erase.mp h).1
  funext i
  by_cases eq : i=j
  · subst i
    unfold mass at even
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ←Finset.sum_erase_add _ y (Finset.mem_univ j),sub] at even
    exact add_left_cancel even
  exact same _ eq

theorem kernel (S V : Finset (Slot E)) (j : Slot E) (v : Vec E)
    (one : part S v=1) (even : mass v=0) (x : Vec E) (zero : mass x=0) :
    (1-proj S V j v).mulVec x=0 ↔ x=0 ∨ x=v := by
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  constructor
  · intro fixed
    have off (i) (ne : i≠j) : x i = v i * part S x := by
      have eq := congrFun fixed i
      simpa [QuantProject.act,QuantProject.column,ne,part] using eq
    rcases (by decide : ∀ a:F, a=0 ∨ a=1) (part S x) with a|a
    · left
      apply off_one j _ (by rw [zero];simp [mass])
      exact fun i ne => by rw [off i ne,a,mul_zero];rfl
    right
    apply off_one j _ (zero.trans even.symm)
    exact fun i ne => by rw [off i ne,a,mul_one]
  rintro (empty|same)
  · rw [empty,Matrix.mulVec_zero]
  subst x
  funext k
  change (∑ i∈S, v i)=1 at one
  rw [QuantProject.act,one,mul_one,QuantProject.column,sub_add_cancel]

theorem oriented (r : Run E) (si : i∈S) (sj : j∉S) (vj : j∈V)
    (odd : part S v≠0) (even : mass v=0) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      isolates w S V v := by
  obtain ⟨z,one,reduce⟩ := QuantLift.lift S v i si odd
  have same : (fun k => (z k : ZMod 2))=v := funext reduce
  have active : part S v=1 := (by decide : ∀ a:F, a≠0 → a=1) _ odd
  obtain ⟨w,hr,paid,left,right⟩ := QuantBook.realize r (proj S V j z)
    (QuantProject.idempotent sj vj one)
  refine ⟨w,hr,paid,?_,?_⟩
  · intro x hx
    have read := (left x 0).mp (hx.trans (map_zero _).symm)
    rw [QuantProject.reduce,same,Matrix.mulVec_zero] at read
    have got := QuantProject.retains (z:=v) sj vj active x
    rw [read] at got
    exact ⟨by simpa [part] using got.1.symm,by simpa [part] using got.2.symm⟩
  intro x hx
  have read := right x 0
  rw [map_zero,Matrix.mulVec_zero,QuantProject.reduce_compl,same] at read
  exact read.trans (kernel S V j v active even x hx)

theorem isolate (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U)
    (hit : bad S U v) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      isolates w S U v := by
  let D := U \ S
  have dj : j∈D := Finset.mem_sdiff.mpr ⟨uj,sj⟩
  have di : i∉D := fun h => (Finset.mem_sdiff.mp h).2 si
  have sum (x : Vec E) : part D x + part S x = part U x :=
    Finset.sum_sdiff inside
  have existsW : ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      isolates w S D v := by
    by_cases a : part S v=0
    · have d : part D v≠0 := by
        have high := hit.2.resolve_left (not_not.mpr a)
        rw [←sum v,a,add_zero] at high
        exact high
      obtain ⟨w,hr,pay,first,last⟩ := oriented r dj di si d hit.1
      exact ⟨w,hr,pay,fun x h => (first x h).symm,last⟩
    exact oriented r si sj dj a hit.1
  obtain ⟨w,hr,paid,left,right⟩ := existsW
  refine ⟨w,hr,paid,fun x h => ⟨(left x h).1,?_⟩,right⟩
  rw [←sum,(left x h).1,(left x h).2,add_zero]

end
end FinalWeave.QuantIsolate
#print axioms FinalWeave.QuantIsolate.kernel
#print axioms FinalWeave.QuantIsolate.oriented
#print axioms FinalWeave.QuantIsolate.isolate
