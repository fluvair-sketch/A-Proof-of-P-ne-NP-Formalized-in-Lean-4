import VLCoinLower

/-! Tight upper bound using an explicitly uniform three-point seed
space. This is not the assumption that a fixed number of fair bits
can sample exactly one third. No randomized complexity collapse. -/
namespace VerifierLift.Query
noncomputable section
open scoped Classical
open Source (Word)
open Known (ID)
variable {x : Word} {m t q : ℕ}

def accept : Probe where
  asks _ := ∅
  votes _ := True
  stable _ _ _ := Iff.rfl

def strategy (x : Word) (S : Finset (ID m)) : Option Bool → Probe
  | none => accept
  | some false => readSet x S
  | some true => readSet x Sᶜ

theorem works (ht : 2≤t) (x : Word) (S : Finset (ID m)) :
    reliable (strategy x S) t x m := by
  intro D
  let bad := wrong (strategy x S) t x D
  have cover : ∃ b : Option Bool, bad ⊆ {b} := by
    by_cases h : D.Nonempty
    · have high := (amplified ht x D).mpr h
      have no : none ∉ bad := fun a =>
        (Finset.mem_filter.mp a).2 (iff_of_true trivial high)
      obtain ⟨i,hi⟩ := h
      by_cases e : i∈S
      · have a : (strategy x S (some false)).votes (oracle x D) :=
          (read_ok _ _ _).mpr ⟨i,e,hi⟩
        have ok : some false ∉ bad := fun r =>
          (Finset.mem_filter.mp r).2 (iff_of_true a high)
        refine ⟨some true,?_⟩
        rintro (_|(_|_)) mem
        · exact (no mem).elim
        · exact (ok mem).elim
        · exact Finset.mem_singleton_self _
      · have a : (strategy x S (some true)).votes (oracle x D) :=
          (read_ok _ _ _).mpr ⟨i,Finset.mem_compl.mpr e,hi⟩
        have ok : some true ∉ bad := fun r =>
          (Finset.mem_filter.mp r).2 (iff_of_true a high)
        refine ⟨some false,?_⟩
        rintro (_|(_|_)) mem
        · exact (no mem).elim
        · exact Finset.mem_singleton_self _
        · exact (ok mem).elim
    · have low := mt (amplified ht x D).mp h
      have reject (T : Finset (ID m)) : ¬ (readSet x T).votes (oracle x D) := by
        intro g
        obtain ⟨i,_,hi⟩ := (read_ok x T D).mp g
        exact h ⟨i,hi⟩
      refine ⟨none,?_⟩
      rintro (_|(_|_)) mem
      · exact Finset.mem_singleton_self _
      · exact ((Finset.mem_filter.mp mem).2 (iff_of_false (reject S) low)).elim
      · exact ((Finset.mem_filter.mp mem).2 (iff_of_false (reject Sᶜ) low)).elim
  obtain ⟨b,h⟩ := cover
  have le := Finset.card_le_card h
  rw [Finset.card_singleton] at le
  change 3*bad.card ≤ _
  rw [Fintype.card_option,Fintype.card_bool]
  omega

theorem mean_exact (x : Word) (S : Finset (ID m)) (f : Answer) :
    (∑ c, ((strategy x S c).asks f).card)=2^m := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  change (∅ : Finset Word).card +
    (((readSet x Sᶜ).asks f).card + ((readSet x S).asks f).card) = _
  rw [Finset.card_empty,zero_add,number,number,Finset.card_compl_add_card,Fintype.card_fin]

def Budget (t : ℕ) (x : Word) (m q : ℕ) :=
  ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (P : C → Probe), reliable P t x m ∧
    ∀ c, ∀ D : Finset (ID m), ((P c).asks (oracle x D)).card ≤ q

theorem optimum_random (ht : 2≤t) (x : Word) (m : ℕ) :
    IsLeast {q | Budget t x m q} ((2^m+1)/2) := by
  constructor
  · have size : (Finset.univ : Finset (ID m)).card=2^m := by rw [Finset.card_univ,Fintype.card_fin]
    obtain ⟨S,_,e⟩ := Finset.exists_subset_card_eq
      (show 2^m/2 ≤ (Finset.univ : Finset (ID m)).card by omega)
    have comp : Sᶜ.card+S.card=2^m := by rw [Finset.card_compl_add_card,Fintype.card_fin]
    refine ⟨Option Bool,inferInstance,inferInstance,strategy x S,works ht x S,?_⟩
    rintro (_|(_|_)) D
    · exact Nat.zero_le _
    · change ((readSet x S).asks _).card ≤ _
      rw [number];omega
    · change ((readSet x Sᶜ).asks _).card ≤ _
      rw [number];omega
  · rintro q ⟨C,f,ne,P,g,cap⟩
    have b := worst_lower ht g (fun c => cap c ∅)
    omega

theorem result (ht : 2≤t) (x : Word) (m : ℕ) :
    (∀ D : Finset (ID m), oracle x D ∈ Complexity.FP ∧ Known.correct (oracle x D) ∧
      Known.debt (oracle x D) (input x m)=D.card ∧
      (Fault.High t (oracle x D) (input x m) ↔ D.Nonempty)) ∧
    IsLeast {n | ∃ p : Probe, exactOn p x m t ∧
      ∀ D : Finset (ID m), (p.asks (oracle x D)).card ≤ n} (2^m) ∧
    IsLeast {q | Budget t x m q} ((2^m+1)/2) ∧
    ∀ S : Finset (ID m), reliable (strategy x S) t x m ∧
      ∀ f, (∑ c, ((strategy x S c).asks f).card)=2^m :=
  ⟨fun D => ⟨(cost _ _).1,(cost _ _).2,amount _ _,amplified ht x D⟩,optimum ht x m,
    optimum_random ht x m,fun S => ⟨works ht x S,mean_exact x S⟩⟩

end
end VerifierLift.Query
