import VLLocalTable

/-!
Unfold a decreasing table into a tree. Pivot rows may repeat. Its
size is a bound on the cost of a nonnegative integer combination of
local tests. Only the logarithm of that cost is needed per pivot.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open LivePairs (Query view)
open Inventory (domain defect)
variable {k L n m : ℕ} {u v : Query} {T R : Finset Query} {s : Letter}
  {w : List Bool} {x : Letter → ℝ} {e : ℝ}

inductive Tree (k : ℕ) (T : Finset Query) : Letter → ℕ → Prop where
  | leaf (u : Query) (a : u∈T) (z : height u=0) (b : ¬boundary u) :
      Tree k T (view k u) 1
  | join (u : Query) (a : u∈T) (h : 0<height u) {i j : ℕ}
      (l : Tree k T (view k (next u false)) i)
      (r : Tree k T (view k (next u true)) j) :
      Tree k T (view k u) (1+i+j)

theorem Tree.expand (t : Tree k T s n) (sub : T⊆R) : Tree k R s n := by
  induction t with
  | leaf u a z b => exact .leaf u (sub a) z b
  | join u a h _ _ l r => exact .join u (sub a) h l r

theorem Tree.positive (t : Tree k T s n) : 0<n := by
  cases t <;> omega

theorem Tree.bound (t : Tree k T s n) (rows : ∀ a∈T, usable a → demand k a x≤e) :
    x s ≤ n * e := by
  induction t with
  | leaf u a z b =>
    have h := rows u a (fun _ => b)
    simpa [demand,z] using h
  | @join u a p i j _ _ l r =>
    have h := rows u a (by unfold usable;omega)
    rw [demand,ite_eq_right (Nat.ne_of_gt p)] at h
    push_cast
    linarith only [h,l,r]

theorem Plan.expand (p : Plan k L T) (a : u∈T) :
    ∃ n, Tree k T (view k u) n ∧ n+1≤2^(below T u).card := by
  suffices loop : ∀ h : ℕ, ∀ u∈T, height u<h →
      ∃ n, Tree k T (view k u) n ∧ n+1≤2^(below T u).card from
    loop (height u+1) u a (Nat.lt_succ_self _)
  intro h
  induction h with
  | zero => intro t _ small;omega
  | succ h ih =>
    intro t mem small
    by_cases z : height t=0
    · have c := Finset.card_pos.mpr
        (show (below T t).Nonempty from ⟨t,Finset.mem_filter.mpr ⟨mem,le_rfl⟩⟩)
      exact ⟨1,.leaf t mem z (p.localRows _ mem z),
        Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 1≤(below T t).card from c)⟩
    have pos := Nat.pos_of_ne_zero z
    obtain ⟨v,b,eq1,l1⟩ := p.arcs t mem pos false
    obtain ⟨u,c,eq2,l2⟩ := p.arcs t mem pos true
    obtain ⟨i,f,xi⟩ := ih v b (by omega)
    obtain ⟨j,g,xj⟩ := ih u c (by omega)
    rw [eq1] at f
    rw [eq2] at g
    refine ⟨_,.join t mem pos f g,?_⟩
    have la := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (strictly mem l1)
    have lb := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (strictly mem l2)
    rw [pow_succ] at la lb
    omega

def Mark (k L : ℕ) (n : ℕ) :=
  ∃ p∈domain L, ∃ w, Follow.Ext p w ∧ Tree k (domain L) (view k p) n

theorem Seal.unroll (z : Seal k L T u w) :
    ∃ n, Mark k L n ∧ n+1≤2^T.card := by
  obtain ⟨p,a,b,r,c,eq⟩ := z
  obtain ⟨n,h,l⟩ := p.expand c
  rw [eq] at h
  exact ⟨n,⟨u,a,w,b,h.expand p.contained⟩,l.trans (Nat.pow_le_pow_right
    (by decide) (Finset.card_le_card (Finset.filter_subset _ _)))⟩

theorem Mark.forces (z : Mark k L n) (f : Fits k L x e) : 1≤((n+1:ℕ):ℝ)*e := by
  obtain ⟨u,a,w,h,t⟩ := z
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact (f.1 u a w h).trans (add_le_add_left (t.bound f.2) e)

theorem Mark.sound (z : Mark k L n) : 0<defect k L := by
  by_contra! stop
  have g := z.forces (upper (Nat.eq_zero_of_le_zero stop))
  norm_num at g

theorem Seal.sound (z : Seal k L T u w) : 0<defect k L := by
  obtain ⟨_,h,_⟩ := z.unroll
  exact h.sound

theorem finite_system (k L : ℕ) :
    (0<defect k L ↔ ∃ T p w, Seal k L T p w) ∧
    (0<defect k L ↔ ∃ n, Mark k L n ∧ n+1≤2^capacity k) ∧
    (defect k L=0 ↔ ∃ x, Fits k L x 0) := by
  refine ⟨⟨exhibit,?_⟩,⟨?_,?_⟩,⟨fun h => ⟨_,upper h⟩,?_⟩⟩
  · rintro ⟨T,p,w,h⟩;exact h.sound
  · intro gap
    obtain ⟨T,p,w,h⟩ := exhibit gap
    obtain ⟨n,m,c⟩ := h.unroll
    exact ⟨n,m,c.trans (Nat.pow_le_pow_right (by decide) h.1.limit)⟩
  · rintro ⟨n,m,_⟩;exact m.sound
  · rintro ⟨x,f⟩
    by_contra! bad
    obtain ⟨T,p,w,h⟩ := exhibit (Nat.pos_of_ne_zero bad)
    obtain ⟨n,z,_⟩ := h.unroll
    have h := z.forces f
    norm_num at h

end
end VerifierLift.Local
