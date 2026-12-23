import LeafJoint

/-! There is a switch with a genuinely hard semantic relevance test.
Reading the switch and certifying what that read resolved are separate
operations. The first is always legal. A positive challenge gives the
same dynamic transition on every deterministic cache implementation. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def ambiguous (A : Set W) := (∃ z∈A, phase z) ∧ (∃ z∈A, ¬phase z)
def pivotal (M : TM k) (S : Set W) (z : W) (n : ℕ) :=
  ambiguous (candidates M S z n) ∧ ¬ambiguous (candidates M S z (n+1))

theorem sub {S T : Set W} (M : TM k) (p : S⊆T) :
    candidates M S x n ⊆ candidates M T x n :=
  fun _ h => ⟨p h.1,h.2⟩

theorem monotone {S : Set W} (M : TM k) (r : n≤x.length) (h : m≤n) :
    candidates M S x n⊆candidates M S x m := by
  rw [Cache.intersection M _ r,Cache.intersection M _ (h.trans r)]
  rintro y ⟨a,b,c⟩
  refine ⟨a,b,?_⟩
  have t := congrArg (List.take m) c
  simpa only [List.take_take,Nat.min_eq_left h] using t

theorem same_before (M : TM k) (u : W) (d e : Bool) :
    z0 u e∈candidates M regular (z0 u d) (index u) := by
  rw [Cache.intersection _ _ (bounds _ _).le]
  exact ⟨good u e,(length _ _).trans (length _ _).symm,(reads _ _).1.trans (reads _ _).1.symm⟩

theorem early (M : TM k) (u : W) (d : Bool) {S : Set W}
    (l : regular⊆S) (h : S⊆Row.legal) :
    ambiguous (candidates M S (z0 u d) (index u)) ↔ u∈SAT.language := by
  constructor
  · rintro ⟨⟨y,a,b⟩,_⟩
    exact (possible M (sub M h a) b).2
  intro p
  exact ⟨⟨_,sub M l (same_before M u d true),(event u true).mpr ⟨p,rfl⟩⟩,
    ⟨_,sub M l (same_before M u d false),fun v => Bool.false_ne_true ((event _ _).mp v).2⟩⟩

theorem late (M : TM k) (u : W) (d : Bool) :
    ¬ambiguous (candidates M regular (z0 u d) (index u+1)) := by
  have f (y : W) (p : y∈candidates M regular (z0 u d) (index u+1)) :
      phase y ↔ u∈SAT.language ∧ d=true :=
    (resolved M (sub M (fun _ t => t.1 : regular⊆Row.legal) p) p.1.2).2
  rintro ⟨⟨y,a,b⟩,⟨z,p,q⟩⟩
  exact q ((f _ p).mpr ((f _ a).mp b))

theorem blocked (M : TM k) (u : W)
    (v : y∈candidates M Row.legal (z0 u false) (index u+1)) : ¬phase y := by
  intro h
  obtain ⟨r,t⟩ := past M v
  have a := (possible M r h).1
  exact Bool.false_ne_true (Option.some.inj (t.symm.trans (place_value r.1 a)))

theorem equivalence (M : TM k) (u : W) (d : Bool) :
    (pivotal M regular (z0 u d) (index u) ↔ u∈SAT.language) ∧
    (pivotal M Row.legal (z0 u false) (index u) ↔ u∈SAT.language) := by
  have e : regular⊆Row.legal := fun _ t => t.1
  refine ⟨(and_iff_left (late M u d)).trans (early M _ _ (Set.Subset.refl _) e),
    (and_iff_left ?_).trans (early M _ _ e (Set.Subset.refl _))⟩
  rintro ⟨⟨y,t,h⟩,_⟩;exact blocked M u t h

theorem first (M : TM k) (p : u∈SAT.language) (d : Bool)
    (l : n≤(z0 u d).length) :
    ambiguous (candidates M regular (z0 u d) n) ↔ n ≤ index u := by
  constructor
  · intro a
    by_contra! f
    have g := monotone (S:=regular) M l f
    obtain ⟨⟨y,b,c⟩,⟨z,q,w⟩⟩ := a
    exact late M u d ⟨⟨y,g b,c⟩,⟨z,g q,w⟩⟩
  intro f
  have g := monotone (S:=regular) M (bounds u d).le f
  exact ⟨⟨_,g (same_before M u d true),(event u true).mpr ⟨p,rfl⟩⟩,
    ⟨_,g (same_before M u d false),fun v => Bool.false_ne_true ((event _ _).mp v).2⟩⟩

theorem hardness (M : TM k) :
    NPComplete {u | pivotal M Row.legal (z0 u false) (index u)} ∧
    (∀ d, NPComplete {u | pivotal M regular (z0 u d) (index u)}) := by
  have t : {u | pivotal M Row.legal (z0 u false) (index u)}=SAT.language :=
    Set.ext fun u => (equivalence M u false).2
  rw [t]
  refine ⟨⟨SAT.language_mem_NP,SAT.NPHard_language⟩,fun d => ?_⟩
  have h : {u | pivotal M regular (z0 u d) (index u)}=SAT.language :=
    Set.ext fun u => (equivalence M u d).1
  rw [h];exact ⟨SAT.language_mem_NP,SAT.NPHard_language⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
