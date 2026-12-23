import QuantPaid

/-! The observation itself need not be fixed per sample. For a
specified family of affordable observations, the samples may each
choose a different observation and a different set of signed literals.
The conclusion uses one observation and one short raw guard. -/
namespace CoastlineQ.Quant.Menu
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits width)
open scoped Classical
noncomputable section

variable {ι : Type} {A : ι → Type} [∀ i, Fintype (A i)]
  (P : Packet) (φ : ∀ i, Bits → A i)

def hit (S : Finset ι) (T : Finset Bits) := ∃ i ∈ S, compatible P (φ i) T

def size (A : ι → Type) [∀ i, Fintype (A i)] (S : Finset ι) :=
  ∑ i ∈ S, (Fintype.card (A i) + 1)

theorem blocked {i : ι} (h : ¬coherent P (φ i)) :
    ∃ T : Finset Bits, (∀ r∈T, r∈rows P) ∧ T.card≤Fintype.card (A i)+1 ∧
      ¬compatible P (φ i) T := by
  rw [helly,Horn.samples] at h
  push Not at h
  obtain ⟨T,u,n,m⟩ := h
  exact ⟨T,u,n,fun q => by obtain ⟨b,g⟩ := literal_iff T |>.mp q;exact m b g⟩

omit [(i : ι) → Fintype (A i)] in
theorem smaller {i : ι} {T U : Finset Bits} (sub : T⊆U) (h : compatible P (φ i) U) :
    compatible P (φ i) T := by
  obtain ⟨b,m⟩ := (literal_iff _).mp h
  exact (literal_iff _).mpr ⟨b,fun r u => m _ (sub u)⟩

theorem simultaneous (S : Finset ι) (no : ∀ i ∈ S, ¬coherent P (φ i)) :
    ∃ T : Finset Bits, (∀ r∈T, r∈rows P) ∧ T.card≤size A S ∧ ¬hit P φ S T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [hit]⟩
  | @insert i S fresh ih =>
    obtain ⟨T,v,l,f⟩ := ih (fun i h => no i (Finset.mem_insert_of_mem h))
    obtain ⟨U,p,k,g⟩ := blocked P φ (no i (Finset.mem_insert_self _ _))
    refine ⟨U∪T,fun r h => (Finset.mem_union.mp h).elim (p r) (v r),?_,?_⟩
    · rw [size,Finset.sum_insert fresh]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add k l)
    · rintro ⟨j,a,b⟩
      rcases Finset.mem_insert.mp a with eq|old
      · subst j
        exact g (smaller P φ (Finset.subset_union_left) b)
      · exact f ⟨j,old,smaller P φ (Finset.subset_union_right) b⟩

theorem adaptive (S : Finset ι) :
    (∃ i∈S, coherent P (φ i)) ↔
    ∀ T : Finset Bits, (∀ r∈T, r∈rows P) → T.card≤size A S → hit P φ S T := by
  constructor
  · rintro ⟨i,u,b,e⟩ T all _
    rw [union] at e
    exact ⟨i,u,(literal_iff T).mpr ⟨b,fun r t => e _ (all r t)⟩⟩
  · intro test
    by_contra! no
    obtain ⟨T,a,k,h⟩ := simultaneous P φ S no
    exact h (test T a k)

theorem paid (S : Finset ι) (B : ι → ℕ) (N : ℕ)
    (cheap : ∀ i∈S, Print.Affordable (width P.w) (B i) (φ i))
    (bill : ∀ i∈S, Print.charge (width P.w) (B i) (Fintype.card (A i))≤N^3) :
    (∃ i∈S, realized P (φ i) N) ↔
    ∀ T : Finset Bits, (∀ r∈T, r∈rows P) → T.card≤size A S → hit P φ S T := by
  rw [←adaptive]
  exact exists_congr fun i => and_congr_right fun u =>
    (realize (cheap i u) (bill i u)).symm

/-- Even for an infinite index set: choose the forcing cores once,
then permit a different model for each assignment of one possible
forbidden row to each index. No finite union bound is needed. -/
theorem diagonal :
    ∃ T : ι → Finset Bits, (∀ i, (∀ r∈T i, r∈left P) ∧ (T i).card≤Fintype.card (A i)) ∧
    ((∃ i, coherent P (φ i)) ↔
      ∀ bad : ι → ↥(right P), ∃ i, compatible P (φ i) (insert (bad i).val (T i))) := by
  choose T t using fun i => exchange P (φ i)
  refine ⟨T,fun i => ⟨(t i).1,(t i).2.1⟩,?_⟩
  constructor
  · rintro ⟨i,h⟩ bad
    obtain ⟨b,p,q⟩ := (t i).2.2.mp h _ (bad i).property
    refine ⟨i,(literal_iff _).mpr ⟨b,?_⟩⟩
    intro r m
    rcases Finset.mem_insert.mp m with e|old
    · rw [e];exact q
    · exact p r old
  · intro all
    by_contra! none
    have obstruction (i : ι) : ∃ r : ↥(right P), ¬compatible P (φ i) (insert r.val (T i)) := by
      have no := mt (t i).2.2.mpr (none i)
      push Not at no
      obtain ⟨r,m,h⟩ := no
      refine ⟨⟨r,m⟩,fun ok => ?_⟩
      obtain ⟨b,v⟩ := (literal_iff _).mp ok
      exact h b (fun _ u => v _ (Finset.mem_insert_of_mem u)) (v r (Finset.mem_insert_self _ _))
    choose bad miss using obstruction
    obtain ⟨i,h⟩ := all bad
    exact miss i h

end
end CoastlineQ.Quant.Menu
#print axioms CoastlineQ.Quant.Menu.diagonal
#print axioms CoastlineQ.Quant.Menu.paid
