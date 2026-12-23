import DoubleLedger

/-! # All ordinary FP attempts on the original packed query

There is no selector input for a challenge, the reference witness, or a
prefix at which the computation will be audited. Each attempt can branch
on the complete public word and can verify the output of other attempts.
-/
namespace CheckedMenu
open PNP Complexity LivePairs OnePoint FixedTests
open scoped Classical
noncomputable section
abbrev Word := List Bool
abbrev Program := {f : Word → Word // f ∈ Complexity.FP}

def good (a : Program) (q : Query) := Follow.Ext q (a.val (packed q))
def domain (a : Program) : Language := {z | ∃ q, z=packed q ∧ Follow.Ext q (a.val z)}
def solves (a : Program) := ∀ q, yes q → good a q
def miss (s : Finset Program) (q : Query) := ∀ a ∈ s, ¬ good a q

theorem poly (a : Program) : domain a ∈ Complexity.P := Follow.success a.property

theorem agrees (a : Program) (q : Query) : packed q ∈ domain a ↔ good a q := by
  constructor
  · rintro ⟨r,h,e⟩
    have first : q.1=r.1 := by simpa [packed] using congrArg pairFst h
    have last : q.2=r.2 := by simpa [packed] using congrArg pairSnd h
    exact (show r=q from Prod.ext first.symm last.symm) ▸ e
  · exact fun p => ⟨_,rfl,p⟩

theorem sound (a : Program) (q : Query) (h : good a q) : yes q := ⟨_,h⟩

def merge (a b : Program) : Program :=
  ⟨fun z => if z ∈ domain a then a.val z else b.val z,
    (show FPPred (fun z => z ∈ domain a) from exists_decisionFn_of_mem_P (poly a)).ite_mem_FP a.property b.property⟩

theorem check (a b : Program) (q : Query) : good (merge a b) q ↔ good a q ∨ good b q := by
  by_cases e : packed q ∈ domain a
  · have h := (agrees a q).mp e
    rw [or_iff_left_of_imp (fun _ => h)]
    simp only [merge,good,ite_eq_left e]
  · have h := mt (agrees a q).mpr e
    rw [or_iff_right h];simp only [merge,good,ite_eq_right e]

def fallback : Program := ⟨id,id_mem_FP⟩

theorem dominate (s : Finset Program) : ∃ f : Program, ∀ q, ¬ good f q → miss s q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fallback,by simp [miss]⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨merge a b,fun q h f mem => ?_⟩
    rw [check] at h
    rcases Finset.mem_insert.mp mem with rfl|hs
    · exact fun ok => h (Or.inl ok)
    · exact hb q (fun ok => h (Or.inr ok)) f hs

/-- The first exchange does not use compactness. It uses a program that
checks and combines the entire finite menu on the same input. -/
theorem finite (D : Set Query) :
    (∀ f, ∃ q ∈ D, yes q ∧ ¬good f q) ↔
    ∀ s : Finset Program, ∃ q ∈ D, yes q ∧ miss s q := by
  constructor
  · intro each s
    obtain ⟨f,dominates⟩ := dominate s
    obtain ⟨q,h,y,n⟩ := each f
    exact ⟨q,h,y,dominates _ n⟩
  · intro joint f
    obtain ⟨q,h,y,n⟩ := joint {f}
    exact ⟨q,h,y,n f (Finset.mem_singleton_self _)⟩

theorem hardwire (q : Query) (h : yes q) : ∃ f, good f q := by
  obtain ⟨w,e⟩ := h
  exact ⟨⟨fun _ => w,constFn_mem_FP w⟩,e⟩

theorem standard_impossible : ¬ ∃ q, yes q ∧ ∀ f, ¬good f q := by
  rintro ⟨q,live,no⟩;obtain ⟨f,e⟩ := hardwire q live;exact no f e

theorem level (f : Program) : ∃ k, ∀ p q, profile p k=profile q k → (good f p ↔ good f q) := by
  obtain ⟨k,hk⟩ := (test_iff _).mp (poly f)
  refine ⟨k,fun p q e => ?_⟩
  rw [← agrees,← agrees]
  exact decide_eq_decide.mp (hk.constant_on_types (u:=packed p) (v:=packed q) ((entry_eq _ _ _).mp e))

theorem r1 : ArithmeticTransfer.SourceTransfer ↔ ∀ a, ∃ q, yes q ∧ ¬good a q := by
  constructor
  · intro r f
    by_contra! solved
    apply LiveFork.r1_language.mp r
    have eq : PrefixLanguage.language = domain f := by
      ext z;constructor
      · rintro ⟨u,v,rfl,y⟩
        exact (agrees f (u,v)).mpr (solved _ y)
      · rintro ⟨q,rfl,h⟩
        exact ⟨q.1,q.2,rfl,sound f q h⟩
    rw [eq];exact poly f
  · intro each
    apply LiveFork.r1_language.mpr
    intro dec
    let A : Language := {z | z ++ [true] ∈ PrefixLanguage.language}
    have ap : A ∈ Complexity.P := mem_P_preimage
      (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP [true])) dec
    obtain ⟨f,hf,run⟩ := Follow.run A ap
    obtain ⟨q,y,no⟩ := each ⟨f,hf⟩
    apply no;apply run q y;intro p hp b forced
    change pair q.1 p ++ [true] ∈ pairLang PrefixLanguage.Live ↔ b=true
    rw [show pair q.1 p ++ [true]=pair q.1 (p++[true]) from List.append_assoc _ _ _,
        mem_pairLang_pair]
    exact (forced.2 true).trans eq_comm
end
end CheckedMenu
