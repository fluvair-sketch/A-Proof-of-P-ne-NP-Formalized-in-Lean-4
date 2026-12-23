import VLLocalTree

/-!
A nonnegative integral combination of the local rows adds to ONE
positive unit. Each individual row has at most three terms. The
coefficient sum can be exponential, but its bit length is linear in
the number of distinct reports used.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open LivePairs (Query view)
open Inventory (domain defect)
variable {k L n : ℕ} {u v : Query} {T : Finset Query} {s : Letter}

def Coeff (k : ℕ) (T : Finset Query) (s : Letter) (m : Query → ℕ) :=
  ∀ x : Letter → ℝ, (∑ i∈T, (m i:ℝ) * demand k i x)=x s

def single (a : Query) (b : Query) : ℕ := if b=a then 1 else 0

theorem singles (mem : u∈T) (x : Letter → ℝ) (k : ℕ) :
    (∑ i∈T, single u i)=1 ∧
    (∑ i∈T, (single u i:ℝ)*demand k i x)=demand k u x := by
  simp [single,ite_mul,mem]

theorem Tree.linear (d : Tree k T s n) :
    ∃ m : Query → ℕ, (∑ i∈T, m i)=n ∧ Coeff k T s m := by
  induction d with
  | leaf u a z b =>
    refine ⟨single u,(singles a 0 k).1,fun x => ?_⟩
    rw [(singles a x k).2,demand,ite_eq_left z,sub_zero]
  | join u a h _ _ l r =>
    obtain ⟨p,c₁,eq₁⟩ := l
    obtain ⟨q,c₂,eq₂⟩ := r
    refine ⟨fun i => single u i+p i+q i,?_,fun x => ?_⟩
    · rw [Finset.sum_add_distrib,Finset.sum_add_distrib,(singles a 0 k).1,c₁,c₂]
    · simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib]
      rw [(singles a x k).2,eq₁ x,eq₂ x,demand,ite_eq_right (Nat.ne_of_gt h)]
      ring

def Circuit (k L : ℕ) (T : Finset Query) (u : Query) (w : List Bool) (m : Query → ℕ) :=
  u∈domain L ∧ Follow.Ext u w ∧ T⊆domain L ∧ (∀ a∈T, usable a) ∧
    Coeff k T (view k u) m

theorem Circuit.lower {w : List Bool} {m : Query → ℕ} (c : Circuit k L T u w m)
    {x : Letter → ℝ} {e : ℝ} (h : Fits k L x e) :
    1≤(((∑ i∈T, m i)+1:ℕ):ℝ)*e := by
  have sum : x (view k u) ≤ ∑ i∈T, (m i:ℝ)*e := by
    rw [← c.2.2.2.2 x]
    exact Finset.sum_le_sum (fun i a => mul_le_mul_of_nonneg_left
      (h.2 i (c.2.2.1 a) (c.2.2.2.1 i a)) (Nat.cast_nonneg _))
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Nat.cast_sum,Finset.sum_mul]
  exact (h.1 u c.1 w c.2.1).trans (add_le_add_left sum e)

theorem Circuit.sound {w : List Bool} {m : Query → ℕ} (c : Circuit k L T u w m) :
    0<defect k L := by
  by_contra! stop
  have h := c.lower (upper (Nat.eq_zero_of_le_zero stop))
  norm_num at h

theorem sparse (k L : ℕ) :
    0<defect k L ↔ ∃ T u w m, Circuit k L T u w m ∧
      Set.InjOn (view k) ↑T ∧ T.card≤capacity k ∧ (∑ i∈T,m i)+1≤2^T.card := by
  constructor
  · intro gap
    obtain ⟨T,u,w,p,a,b,v,c,eq⟩ := exhibit gap
    obtain ⟨n,t,le⟩ := p.expand c
    rw [eq] at t
    obtain ⟨m,sz,linear⟩ := t.linear
    exact ⟨T,u,w,m,⟨a,b,p.contained,p.localRows,linear⟩,p.distinct,p.limit,by
      rw [sz]
      exact le.trans (Nat.pow_le_pow_right (by decide) (Finset.card_le_card
        (Finset.filter_subset _ _)))⟩
  · rintro ⟨T,u,w,m,ok,_⟩
    exact ok.sound

/-- It suffices to test single-coordinate readings on the actual
    row supports, not to quantify effectively over real vectors. -/
def row (k : ℕ) (a : Query) (t : Letter) : ℝ :=
  demand k a (fun s => if s=t then 1 else 0)

def support (k : ℕ) (T : Finset Query) (s : Letter) :=
  insert s ((T.image (view k)) ∪ T.image (fun a => view k (next a false)) ∪
    T.image (fun a => view k (next a true)))

theorem basis (k : ℕ) (T : Finset Query) (s : Letter) (a : Query) (h : a∈T)
    (x : Letter → ℝ) : (∑ t∈support k T s, x t*row k a t)=demand k a x := by
  have z : view k a∈support k T s := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
  have y : view k (next a false)∈support k T s := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  have u : view k (next a true)∈support k T s := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  by_cases b : height a=0 <;> simp [row,demand,b,mul_sub,mul_add,mul_ite,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,z,y,u]

theorem finite_test (k : ℕ) (T : Finset Query) (s : Letter) (m : Query → ℕ) :
    Coeff k T s m ↔ ∀ t∈support k T s, (∑ i∈T, (m i:ℝ)*row k i t) =
      if s=t then 1 else 0 := by
  constructor
  · exact fun h t _ => h (fun a => if a=t then 1 else 0)
  · intro test x
    have mem : s∈support k T s := Finset.mem_insert_self _ _
    calc
      _ = ∑ i∈T, (m i:ℝ) * ∑ t∈support k T s, x t*row k i t := by
        exact Finset.sum_congr rfl fun i hi => by rw [basis _ _ _ i hi x]
      _ = ∑ t∈support k T s, x t * ∑ i∈T, (m i:ℝ)*row k i t := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = ∑ t∈support k T s, x t * (if s=t then 1 else 0) :=
        Finset.sum_congr rfl fun t ht => by rw [test t ht]
      _ = x s := by simp [mul_ite,mem]

end
end VerifierLift.Local
