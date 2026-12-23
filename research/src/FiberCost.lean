import FiberDecision

/-! Literal port mismatches counted on all equal-length addresses of
the SAME instance. The return leg is read in the coordinates which
seal the final seam. No total is reduced modulo two before counting. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (span repeated SAT3)
open Stars (W)
open scoped Classical
noncomputable section

def ports (x : W) := keySet (span x) (fun a => a.length = span x)
theorem allowed {x a : W} : a ∈ ports x ↔ a.length = span x := by
  rw [ports,mem_keySet]
  exact ⟨And.right,fun e => ⟨e.le,e⟩⟩

def bit (p : Bool) : ℕ := if p then 1 else 0
def localCost (y : W) (d : W → Bool) (a : W) :=
  bit (marked y a ^^ d a) + bit (d a ^^ marked y (flip a))
def cost (x y : W) (d : W → Bool) := ∑ a ∈ ports x, localCost y d a
def extras (x y : W) (d : W → Bool) :=
  (ports x).filter fun a => d a=true ∧ ¬gap y a
def retained (x : W) (d : W → Bool) := ∃ a ∈ ports x, d a=true
def single (x : W) (d : W → Bool) := ∃! a, a ∈ ports x ∧ d a=true

/-- The actual triple of mismatches when the external seam is shut:
only the two remaining comparisons contribute. -/
theorem sealed (y a : W) (d : W → Bool) :
    let r := chain y flip
    let q : Route.Check W W W := ⟨marked y,d ∘ pairSnd,marked y ∘ flip⟩
    r.joint q a = false ∧
      bit (r.d1 q a) + bit (r.d2 q a) + bit (r.joint q a) = localCost y d a := by
  simp only [chain,Route.joint,Route.lap,Route.d1,Route.d2,localCost,
    Function.comp_apply,pairSnd_pair,Bool.xor_self,bit,ite_false,Bool.false_eq_true,Nat.add_zero,
    and_self]

theorem flipped {x y h : W} (ok : Built x y) (hole : Shores.hole y h) (a : W) :
    (marked y a = true ↔ a=h) ∧ (marked y (flip a) = true ↔ a=flip h) := by
  simp only [marked,decide_eq_true_eq,singleton ok hole]
  exact ⟨trivial,⟨fun e => (twice a).symm.trans (congrArg flip e),
    fun e => (congrArg flip e).trans (twice h)⟩⟩

theorem pointwise {x y h : W} (ok : Built x y) (hole : Shores.hole y h)
    (d : W → Bool) (a : W) :
    localCost y d a =
      (if a=h then 1 else 0) + (if a=flip h then 1 else 0) +
      2*(if d a = true ∧ ¬gap y a then 1 else 0) := by
  obtain ⟨p,q⟩ := flipped ok hole a
  have unique : ¬(marked y a = true ∧ marked y (flip a) = true) := by
    rintro ⟨l,r⟩
    exact free (pos ok hole) ((q.mp r).symm.trans (p.mp l))
  have left : (if a=h then (1:ℕ) else 0) = bit (marked y a) := by simp [bit,p]
  have right : (if a=flip h then (1:ℕ) else 0) = bit (marked y (flip a)) := by simp [bit,q]
  rw [left,right,localCost]
  by_cases c : d a = true ∧ ¬gap y a
  · rw [ite_eq_left c]
    have same : marked y a = marked y (flip a) := not_not.mp c.2
    rw [same,c.1]
    rw [same] at unique
    cases u : marked y (flip a) <;> simp [u,bit] at *
  · rw [ite_eq_right c]
    have bound : ¬(d a=true ∧ ¬marked y a ≠ marked y (flip a)) := c
    exact (by decide : ∀ l r t : Bool, ¬(l=true ∧ r=true) → ¬(t=true ∧ ¬ l≠r) →
      bit (l ^^ t) + bit (t ^^ r) = bit l + bit r + 2*0) _ _ _ unique bound

/-- An exact integer identity, including extra cancelling pairs. -/
theorem exact_cost {x y : W} (ok : Built x y) (d : W → Bool) :
    cost x y d = 2 + 2*(extras x y d).card := by
  obtain ⟨h,u,_⟩ := unique ok
  have one : h ∈ ports x := allowed.mpr ((ok.2.1 _).mp u.1)
  have two : flip h ∈ ports x := allowed.mpr ((len_flip _).trans (allowed.mp one))
  have count : (∑ a ∈ ports x, if d a=true ∧ ¬gap y a then (1:ℕ) else 0) =
      (extras x y d).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  rw [cost]
  simp_rw [pointwise ok u d]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,count]
  simp [one,two]

theorem minimum_iff {x y : W} (ok : Built x y) (d : W → Bool) :
    cost x y d = 2 ↔ ∀ a ∈ ports x, d a=true → gap y a := by
  rw [exact_cost ok]
  have cut : 2 + 2*(extras x y d).card = 2 ↔ extras x y d = ∅ := by
    rw [← Finset.card_eq_zero];omega
  rw [cut,Finset.eq_empty_iff_forall_notMem]
  simp [extras]

theorem dropping {x y : W} (ok : Built x y) :
    cost x y (fun _ => false) = 2 ∧ ¬retained x (fun _ => false) := by
  rw [minimum_iff ok]
  simp [retained]

theorem exact_pair {x y : W} (ok : Built x y) (d : W → Bool)
    (min : cost x y d = 2) (somewhere : retained x d)
    (a : W) (len : a.length = span x) :
    gap y a ↔ d a = true ∨ d (flip a) = true := by
  obtain ⟨h,hole,_⟩ := unique ok
  have safe := (minimum_iff ok d).mp min
  constructor
  · intro hit
    obtain ⟨b,p,t⟩ := somewhere
    have bHit := safe b p t
    have same : b=a ∨ b=flip a := by
      rcases (endpoints ok hole a).mp hit with rfl|rfl
      · exact (endpoints ok hole b).mp bHit
      · rw [twice,or_comm];exact (endpoints ok hole b).mp bHit
    rcases same with e|e
    · exact Or.inl (e ▸ t)
    · exact Or.inr (e ▸ t)
  · rintro (p|p)
    · exact safe _ (allowed.mpr len) p
    · have h' := safe _ (allowed.mpr ((len_flip _).trans len)) p
      rwa [gap,twice,ne_comm] at h'

theorem attained {x y : W} (ok : Built x y) :
    (cost x y (marked y) = 2 ∧ single x (marked y)) ∧
    (cost x y (marked y ∘ flip) = 2 ∧ single x (marked y ∘ flip)) := by
  obtain ⟨h,hole,_⟩ := unique ok
  have len := (ok.2.1 _).mp hole.1
  have a := flipped ok hole h
  have b := flipped ok hole (flip h)
  have c := fun t => flipped ok hole t
  rw [minimum_iff ok,minimum_iff ok]
  exact ⟨⟨fun t _ hit => (endpoints ok hole t).mpr (Or.inl ((c t).1.mp hit)),
    ⟨h,⟨allowed.mpr len,a.1.mpr rfl⟩,fun t p => (c t).1.mp p.2⟩⟩,
    ⟨fun t _ hit => (endpoints ok hole t).mpr (Or.inr ((c t).2.mp hit)),
    ⟨flip h,⟨allowed.mpr ((len_flip _).trans len),b.2.mpr rfl⟩,fun t p => (c t).2.mp p.2⟩⟩⟩

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.sealed
#print axioms BarrierRoundTrip.Thread.exact_cost
#print axioms BarrierRoundTrip.Thread.minimum_iff
#print axioms BarrierRoundTrip.Thread.dropping
#print axioms BarrierRoundTrip.Thread.exact_pair
#print axioms BarrierRoundTrip.Thread.attained
