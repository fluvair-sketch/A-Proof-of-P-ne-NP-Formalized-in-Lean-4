import JointScale
import PNP.Projection

/-! A genuine common boundary for all observers below the product
bound, by the original compactness theorem. The tests in this class
may also include any predicate that is eventually constant *within*
each equal-length family. This forces both lifts onto that family. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset Filter
open PNP.Observation (AgreeOn HasCommonBoundary)
open scoped Classical
noncomputable section
variable {L : Language} {w : ℕ → ℕ}
variable (q : Schedule L w)

theorem positive (k : ℕ) (p : 0<k) : 0<(q.row k).h*(q.row k).c := by
  obtain ⟨a,_,v⟩ := q.fits k p
  by_contra! m
  rw [show (q.row k).h*(q.row k).c=0 by omega,mul_zero] at v
  have hi : 0<(q.row k).N^2 := Nat.pow_pos (by omega)
  omega

theorem collect (B : Finset (observed q)) (r : ℕ) : ∃ n, ∀ k≥n, let t := q.row k
    ∃ x, r*x<t.h*t.c ∧ Evidence t.c
      (fun a b => ∀ d∈B, reads t.data d.val a b) x := by
  induction B using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨1,fun k p => ?_⟩
    dsimp only
    refine ⟨0,by rw [mul_zero];exact positive q k p,fun _ _ => [],
      fun _ => by simp,?_⟩
    simp
  | insert i B _ ih =>
    obtain ⟨n,a⟩ := test q i.property (2*r)
    obtain ⟨m,b⟩ := ih (2*r)
    refine ⟨max n m,fun k t => ?_⟩
    obtain ⟨x,v,h⟩ := a k (by omega)
    obtain ⟨y,u,l⟩ := b k (by omega)
    dsimp only
    refine ⟨x+y,by nlinarith,?_⟩
    simp only [Finset.forall_mem_insert]
    exact join h l

theorem finite (B : Finset (observed q)) :
    ∃ n, ∀ k≥n, let t := q.row k
      ∃ a b, a≠b ∧
        t.data.input a b∈L ∧ t.data.input a a∉L ∧
        AgreeOn B (t.data.input a b) (t.data.input a a) ∧
        AgreeOn B (t.data.input a b) (t.data.input b a) ∧
        AgreeOn B (t.data.input a b) (t.data.input b b) := by
  obtain ⟨n,h⟩ := collect q B 1
  refine ⟨n,fun k p => ?_⟩
  obtain ⟨x,l,u⟩ := h k p
  rw [one_mul] at l
  let t := q.row k
  let _ := t.finite
  have diff : ∃ a b : t.A, a≠b ∧ ∀ d∈B, reads t.data d.val a b := by
    by_contra no
    have all (a b : t.A) (r : ∀ d∈B, reads t.data d.val a b) : a=b :=
      Classical.byContradiction fun e => no ⟨a,b,e,r⟩
    exact not_lt_of_ge (charge t.count u all) l
  obtain ⟨a,b,ne,v⟩ := diff
  exact ⟨a,b,ne,(t.data.truth _ _).mpr ne,mt (t.data.truth _ _).mp (fun e => e rfl),
    fun d r => (v d r).2.1.symm,
    fun d r => (v d r).2.1.symm.trans (v d r).2.2,
    fun d r => (v d r).2.1.symm.trans (v d r).1⟩

theorem boundary : HasCommonBoundary (observed q) L := by
  apply (PNP.Observation.hasCommonBoundary_iff_finiteCollisions _ _).mpr
  intro B
  obtain ⟨n,h⟩ := finite q B
  obtain ⟨a,b,_,u,v,r,_⟩ := h n le_rfl
  exact ⟨_,_,u,v,r⟩

def tail (n : ℕ) : Language :=
  {x | ∃ k≥n, ∃ a b : (q.row k).A, x=(q.row k).data.input a b}

theorem tails : ∃ u v : Ultrafilter (List Bool), L∈u ∧ L∉v ∧
    (∀ D∈observed q, D∈u ↔ D∈v) ∧ ∀ n, tail q n∈u ∧ tail q n∈v := by
  obtain ⟨u,v,a,b,t⟩ := boundary q
  have no := Ultrafilter.compl_mem_iff_notMem.mp b
  refine ⟨u,v,a,no,t,fun n => ?_⟩
  have h : tail q n∈observed q := .inr ⟨n,fun k ge i j p r =>
    iff_of_true ⟨k,ge,i,j,rfl⟩ ⟨k,ge,p,r,rfl⟩⟩
  have e : L∩(tail q n)ᶜ∈observed q := by
    right
    exact ⟨n,fun k ge i j p r => iff_of_false
      (fun u => u.2 ⟨k,ge,i,j,rfl⟩) (fun u => u.2 ⟨k,ge,p,r,rfl⟩)⟩
  have m : tail q n∈u := by
    by_contra absent
    have left : L∩(tail q n)ᶜ∈u :=
      inter_mem a (Ultrafilter.compl_mem_iff_notMem.mpr absent)
    exact no (mem_of_superset ((t _ e).mp left) Set.inter_subset_left)
  exact ⟨m,(t _ h).mp m⟩

end
end KnotRoundTrip.Next.JointObservation
