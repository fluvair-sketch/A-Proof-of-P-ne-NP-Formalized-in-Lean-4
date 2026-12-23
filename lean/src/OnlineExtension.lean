import ExtensionTree
import RawTree

/-!
# Online simulation of arbitrary multiquadratic extension queries

Fix any finite Boolean cube. The simulated tree selects its next field
and point after the preceding answers. For a transcript with probe set Q,
the simulator has inspected a set of Boolean vertices of size at most |Q|.
These sets are increasing, although one new probe can expose several new
vertices. Answers are chosen consistently with all previous replies.

This is a deterministic decision-tree simulation. The proof uses choice
and provides no polynomial bound on computation between queries.
-/
namespace BarrierRoundTrip.OnlineExtension
open MvPolynomial Finset
open ExtensionBound (Tree Probe Spike vertex forbidden forbidden_le hide)
open scoped Classical
noncomputable section

section Read
variable {X : Type}

/-- Read a prescribed batch once in the supplied order, then follow the
subtree chosen by that batch. Values outside the batch default to false. -/
private def batch : List X → ((X → Bool) → Raw.Tree X) → Raw.Tree X
  | [], k => k (fun _ => false)
  | x::xs, k => .ask x fun b => batch xs (fun s => k (fun y => if y=x then b else s y))

private theorem batch_run (xs : List X) (k : (X → Bool) → Raw.Tree X) (t : X → Bool) :
    ∃ s : X → Bool, (∀ x ∈ xs, s x = t x) ∧ (batch xs k).run t = (k s).run t := by
  induction xs generalizing k with
  | nil => exact ⟨fun _ => false,by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨s,eq,run⟩ := ih (fun v => k (fun y => if y=x then t x else v y))
    refine ⟨fun y => if y=x then t x else s y,?_,run⟩
    intro y mem
    by_cases e : y=x
    · simp [e]
    · exact (ite_eq_right e).trans (eq y ((List.mem_cons.mp mem).resolve_left e))

private theorem batch_depth (xs : List X) (k : (X → Bool) → Raw.Tree X)
    {cost budget : ℕ} (ok : ∀ s, (k s).depth + cost ≤ budget) :
    (batch xs k).depth + cost ≤ budget + xs.length := by
  induction xs generalizing k with
  | nil => exact ok _
  | cons x xs ih =>
    have branch (b : Bool) :
        (batch xs (fun s => k (fun y => if y=x then b else s y))).depth + cost ≤
          budget + xs.length := ih _ (fun _ => ok _)
    rw [batch,Raw.Tree.depth,List.length_cons]
    have l := branch false
    have r := branch true
    omega
end Read

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {σ : Type} [Fintype σ]

abbrev Table (σ : Type) := (σ → Bool) → Bool
abbrev Family {ι : Type*} (K : ι → Type) [∀ i, Field (K i)] (σ : Type) :=
  ∀ i, MvPolynomial σ (K i)

def Extends (t : Table σ) (P : Family K σ) : Prop :=
  ∀ i, (∀ j, degreeOf j (P i) ≤ 2) ∧
    ∀ a, eval (vertex a) (P i) = if t a then 1 else 0

def Agrees (Q : Finset (Probe K σ)) (P H : Family K σ) : Prop :=
  ∀ x ∈ Q, eval x.2 (P x.1) = eval x.2 (H x.1)

def silent (Q : Finset (Probe K σ)) (a : σ → Bool) : Prop :=
  ∃ P : Family K σ, (∀ i, Spike a (P i)) ∧ ∀ x ∈ Q, eval x.2 (P x.1) = 0

def exposed (Q : Finset (Probe K σ)) : Finset (σ → Bool) :=
  univ.filter fun a => ¬silent Q a

theorem exposed_le (Q : Finset (Probe K σ)) : (exposed Q).card ≤ Q.card := by
  apply le_trans _ (forbidden_le Q)
  apply Finset.card_le_card
  intro a h
  by_contra free
  exact (mem_filter.mp h).2 (hide free)

omit [∀ i, Fintype (K i)] in
theorem exposed_mono {Q Q' : Finset (Probe K σ)} (sub : Q ⊆ Q') :
    exposed Q ⊆ exposed Q' := by
  intro a h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨P,one,quiet⟩
  exact (mem_filter.mp h).2 ⟨P,one,fun x m => quiet x (sub m)⟩

omit [∀ i, Fintype (K i)] in
/-- Change all as-yet unexposed Boolean values simultaneously, without
changing any field reply on the actual transcript. -/
theorem repair (Q : Finset (Probe K σ)) (s t : Table σ) (P : Family K σ)
    (valid : Extends s P) (same : ∀ a ∈ exposed Q, t a = s a) :
    ∃ H : Family K σ, Extends t H ∧ Agrees Q P H := by
  let delta (a : σ → Bool) (i : ι) : K i :=
    (if t a then 1 else 0) - (if s a then 1 else 0)
  have one (a : σ → Bool) : ∃ D : Family K σ,
      (∀ i j, degreeOf j (D i) ≤ 2) ∧
      (∀ i b, eval (vertex b) (D i) = if b=a then delta a i else 0) ∧
      (∀ x ∈ Q, eval x.2 (D x.1) = 0) := by
    by_cases eq : t a = s a
    · exact ⟨fun _ => 0,by simp,by simp [delta,eq],by simp⟩
    · have free : silent Q a := by
        by_contra no
        exact eq (same a (mem_filter.mpr ⟨mem_univ _,no⟩))
      obtain ⟨F,spike,zero⟩ := free
      refine ⟨fun i => C (delta a i) * F i,fun i j =>
        (degreeOf_C_mul_le _ _ _).trans ((spike i).1 j),?_,?_⟩
      · intro i b
        rw [map_mul,eval_C,(spike i).2]
        split <;> simp
      · intro x m
        rw [map_mul,zero x m,mul_zero]
  choose D low val quiet using one
  refine ⟨fun i => P i + ∑ a, D a i,?_,?_⟩
  · intro i
    constructor
    · intro j
      exact (degreeOf_add_le _ _ _).trans (max_le ((valid i).1 j)
        ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => low a i j)))
    · intro b
      rw [map_add,map_sum,(valid i).2]
      simp only [val,Finset.sum_ite_eq,mem_univ,ite_true,delta]
      rw [add_comm,sub_add_cancel]
  · intro x hx
    rw [map_add,map_sum,sum_eq_zero (fun a _ => quiet a x hx),add_zero]

/-- At a node, credit is the number of distinct algebraic probes already
asked minus the number of Boolean points already exposed. The proof does
not assume that each probe exposes at most one *new* Boolean point. -/
theorem online (R : Tree K σ) (Q : Finset (Probe K σ)) (s : Table σ)
    (P : Family K σ) (valid : Extends s P) :
    ∃ S : Raw.Tree (σ → Bool), S.depth + (exposed Q).card ≤ R.depth + Q.card ∧
      ∀ t : Table σ, (∀ a ∈ exposed Q, t a = s a) →
        ∃ H : Family K σ, Extends t H ∧ Agrees Q P H ∧ S.run t = R.run H := by
  induction R generalizing Q s P with
  | leaf b =>
    refine ⟨.leaf b,?_,fun t h => ?_⟩
    · exact Nat.add_le_add_left (exposed_le Q) 0
    · obtain ⟨H,ok,e⟩ := repair Q s t P valid h
      exact ⟨H,ok,e,rfl⟩
  | ask i x next ih =>
    let q : Probe K σ := ⟨i,x⟩
    let Q' := insert q Q
    let D := exposed Q' \ exposed Q
    have sub : Q ⊆ Q' := subset_insert _ _
    have added : D.card + (exposed Q).card = (exposed Q').card :=
      card_sdiff_add_card_eq_card (exposed_mono sub)
    have branch (r : Table σ) : ∃ S : Raw.Tree (σ → Bool),
        S.depth + (exposed Q').card ≤ (Tree.ask i x next).depth + Q.card ∧
        ∀ t : Table σ, (∀ a ∈ exposed Q, t a = s a) → (∀ a ∈ D, r a = t a) →
          ∃ H : Family K σ, Extends t H ∧ Agrees Q P H ∧
            S.run t = (Tree.ask i x next).run H := by
      let s' : Table σ := fun a => if a ∈ D then r a else s a
      have same : ∀ a ∈ exposed Q, s' a = s a := fun a m =>
        ite_eq_right (fun h => (mem_sdiff.mp h).2 m)
      obtain ⟨P',ok,prev⟩ := repair Q s s' P valid same
      let y := eval x (P' i)
      obtain ⟨S,limit,works⟩ := ih y Q' s' P' ok
      refine ⟨S,?_,fun t old fresh => ?_⟩
      · have more : Q'.card ≤ Q.card + 1 := card_insert_le _ _
        have room : (next y).depth ≤ univ.sup (fun z => (next z).depth) :=
          Finset.le_sup (f:=fun z => (next z).depth) (mem_univ y)
        rw [Tree.depth]
        omega
      · have fits : ∀ a ∈ exposed Q', t a = s' a := by
          intro a m
          by_cases e : a ∈ exposed Q
          · exact (old a e).trans (same a e).symm
          · have new : a ∈ D := mem_sdiff.mpr ⟨m,e⟩
            exact (fresh a new).symm.trans (ite_eq_left new).symm
        obtain ⟨H,h,agree,e⟩ := works t fits
        refine ⟨H,h,fun a m => (prev a m).trans (agree a (sub m)),?_⟩
        have answer : y = eval x (H i) := agree q (mem_insert_self _ _)
        rw [Tree.run,← answer]
        exact e
    choose k bound result using branch
    refine ⟨batch D.toList k,?_,fun t fixed => ?_⟩
    · have total := batch_depth D.toList k bound
      rw [length_toList] at total
      omega
    · obtain ⟨r,seen,e⟩ := batch_run D.toList k t
      obtain ⟨H,ok,eq,h⟩ := result r t fixed fun a m => seen a (mem_toList.mpr m)
      exact ⟨H,ok,eq,e.trans h⟩

/-- Every Boolean table is assigned an actual legal completion, chosen
along the path. No uniform extension evaluator is asserted. -/
theorem realization (R : Tree K σ) :
    ∃ S : Raw.Tree (σ → Bool), S.depth ≤ R.depth ∧
      ∀ t : Table σ, ∃ P : Family K σ, Extends t P ∧ S.run t = R.run P := by
  have zero : Extends (fun _ : σ → Bool => false) (fun i : ι => (0 : MvPolynomial σ (K i))) := by
    intro i
    exact ⟨by simp,by simp⟩
  obtain ⟨S,bound,ok⟩ := online R ∅ _ _ zero
  have empty : exposed (∅ : Finset (Probe K σ)) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero (exposed_le _))
  simp only [empty,card_empty,Nat.add_zero] at bound
  refine ⟨S,bound,fun t => ?_⟩
  obtain ⟨P,h,_,e⟩ := ok t (by simp [empty])
  exact ⟨P,h,e⟩

theorem simulate (G : Table σ → Bool) (R : Tree K σ)
    (correct : ∀ t P, Extends t P → R.run P = G t) :
    ∃ S : Raw.Tree (σ → Bool), S.depth ≤ R.depth ∧ ∀ t, S.run t = G t := by
  obtain ⟨S,le,works⟩ := realization R
  refine ⟨S,le,fun t => ?_⟩
  obtain ⟨P,ok,e⟩ := works t
  exact e.trans (correct t P ok)

/-- The reverse simulation simply queries the chosen field at Boolean
vertices. The next bit is determined from the exact field answer. -/
def liftTree (i : ι) : Raw.Tree (σ → Bool) → Tree K σ
  | .leaf b => .leaf b
  | .ask x next => .ask i (vertex x) (fun v => liftTree i (next (decide (v=1))))

omit [Fintype σ] in
theorem lift_depth (i : ι) (S : Raw.Tree (σ → Bool)) : (liftTree (K:=K) i S).depth ≤ S.depth := by
  induction S with
  | leaf => exact le_rfl
  | ask x next ih =>
    rw [liftTree,Tree.depth,Raw.Tree.depth]
    apply Nat.succ_le_succ
    apply Finset.sup_le
    intro v _
    apply (ih _).trans
    cases decide (v=1)
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

omit [∀ i, Fintype (K i)] [Fintype σ] in
theorem lift_run (i : ι) (S : Raw.Tree (σ → Bool)) (t : Table σ)
    (P : Family K σ) (valid : Extends t P) : (liftTree i S).run P = S.run t := by
  induction S with
  | leaf => rfl
  | ask x next ih =>
    rw [liftTree,Tree.run,(valid i).2,Raw.Tree.run]
    cases eq : t x <;> simp [ih]

/-- The deterministic query budgets coincide on every promise, including
the unrestricted domain. Computation and the description length of the
simulating tree are not charged in either model. -/
theorem no_gain (i : ι) (promise : Table σ → Prop) (G : Table σ → Bool) (d : ℕ) :
    (∃ R : Tree K σ, R.depth ≤ d ∧
      ∀ t P, promise t → Extends t P → R.run P = G t) ↔
    (∃ S : Raw.Tree (σ → Bool), S.depth ≤ d ∧ ∀ t, promise t → S.run t = G t) := by
  constructor
  · rintro ⟨R,le,correct⟩
    obtain ⟨S,limit,exec⟩ := realization R
    refine ⟨S,limit.trans le,fun t ht => ?_⟩
    obtain ⟨P,valid,eq⟩ := exec t
    exact eq.trans (correct t P ht valid)
  · rintro ⟨S,le,correct⟩
    exact ⟨liftTree i S,(lift_depth i S).trans le,
      fun t P ht valid => (lift_run i S t P valid).trans (correct t ht)⟩

end
end BarrierRoundTrip.OnlineExtension

#print axioms BarrierRoundTrip.OnlineExtension.exposed_le
#print axioms BarrierRoundTrip.OnlineExtension.repair
#print axioms BarrierRoundTrip.OnlineExtension.online
#print axioms BarrierRoundTrip.OnlineExtension.realization
#print axioms BarrierRoundTrip.OnlineExtension.simulate
#print axioms BarrierRoundTrip.OnlineExtension.no_gain
