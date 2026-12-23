import FourthObserver

/-! The complete P board and even a promised positive answer may be fixed before the observer is chosen. It sees point values of the extension afterward. For a set of N allowed interior zero locations, the optimal worst-case number of exact value queries is N−1. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Collision
open Apex (Point)
open unitInterval
open scoped ContinuousMap ComplexConjugate
variable {S : Set Point} {r : ℤ} {b s : Bool} {ε δ : ℝ}

abbrev Zone (x : W) := ↥(surface (middle x) true)
def eligible (r : ℤ) (P : Finset (Zone x)) (f : C(Zone x,ℂ)) :=
  boundary _ r f ∧ ∃ q∈P, ∀ p, f p=0 ↔ p=q
def standard (r : ℤ) (p : Zone x) := view r p.val
def patched (r : ℤ) (q : Zone x) (S : Finset (Zone x)) (v : inside q.val) :
    C(Zone x,ℂ) := ⟨fun p => patch r q.val (S.image Subtype.val) p.val,
      (patch_c r v _).comp continuous_subtype_val⟩
theorem corner (p : Zone x) : p.val∈Apex.link (mark x) true :=
  (shape _ _).subset p.2
theorem available (k : r≠0) (P S : Finset (Zone x)) (h : ∀ q∈P, inside q.val)
    (c : S.card<P.card) :
    ∃ f : C(Zone x,ℂ), eligible r P f ∧ ∀ p∈S, f p=standard r p := by
  have notsub : ¬(P ⊆ S) := fun y => not_le_of_gt c (Finset.card_le_card y)
  obtain ⟨q,t,no⟩ := Finset.not_subset.mp notsub
  let F := patched r q S (h q t)
  have point (p : Zone x) : F p=0 ↔ p=q := by
    exact (zero_iff _ _ _ _).trans ((at_zero k (h q t) (corner p)).trans Subtype.val_inj)
  refine ⟨F,⟨⟨some_inside _ _,pinned _ _ _⟩,q,t,point⟩,fun p v => ?_⟩
  refine agrees (Finset.mem_image_of_mem Subtype.val v) (fun u => ?_)
  exact no (((point p).mp ((zero_iff _ _ _ _).mpr u)) ▸ v)

def good (P : Finset (Zone x)) (r : ℤ) (n : ℕ) :=
  ∃ u : Survey (Zone x), ∀ f : C(Zone x,ℂ), eligible r P f →
    Survey.queries f u≤n ∧ f (Survey.output f u)=0
theorem exact_queries (k : r≠0) (P : Finset (Zone x)) (p : P.Nonempty)
    (h : ∀ q∈P, inside q.val) (n : ℕ) :
    good P r n ↔ P.card≤n+1 := by
  constructor
  · rintro ⟨u,t⟩
    by_contra! c
    obtain ⟨q,_⟩ := p
    let v := Survey.cut q n u
    let a : Zone x → ℂ := standard r
    let S := insert (Survey.output a v) (Survey.transcript a v)
    have l : S.card<P.card :=
      lt_of_le_of_lt ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Survey.limit a v).trans (Survey.cutoff q a u n)))) c
    obtain ⟨f,w,g⟩ := available k P S h l
    obtain ⟨b,y⟩ := t f w
    have z : Survey.output f v=Survey.output a v :=
      Survey.agree fun i d => g i (Finset.mem_insert_of_mem d)
    have e := (Survey.exact_output q b).symm.trans z
    rw [e,g _ (Finset.mem_insert_self _ _)] at y
    exact nonvanishing _ k y
  intro b
  obtain ⟨u,m,l⟩ := Survey.sufficient P p
  refine ⟨u,fun f h => ⟨by have := m f;omega,?_⟩⟩
  obtain ⟨_,q,t,a⟩ := h
  exact l f ⟨q,t,(a q).mpr rfl⟩

end Collision

end
end KnotRoundTrip.Next.Fourth
