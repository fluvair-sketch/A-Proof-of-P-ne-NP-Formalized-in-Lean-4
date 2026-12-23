import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

/-! Exchange on a finite common set of observation labels. A single
subset of the positive rows forces the entire least model, independently
of the negative rows. Implications can have any number of old premises.
Even the row universe need not be finite. -/
namespace CoastlineQ.Quant.Horn
open scoped Classical
noncomputable section

variable {α ρ : Type} (R : ρ → Finset α → Prop) (I J : Set ρ)
def grows := ∀ r ∈ I, ∀ a, ¬R r a →
  ∃ x ∉ a, ∀ b, a ⊆ b → R r b → x ∈ b
def down := ∀ r ∈ J, ∀ a b, a ⊆ b → R r b → R r a

def obey (S : Finset ρ) (a : Finset α) := ∀ r ∈ S, R r a
def solves := ∃ a, ∀ r ∈ I ∪ J, R r a
def basis (S : Finset ρ) (a : Finset α) :=
  (∀ r ∈ S, r∈I) ∧ S.card≤a.card ∧ ∀ b, obey R S b → a⊆b
def core (S : Finset ρ) (a : Finset α) := basis R I S a ∧ ∀ r ∈ I, R r a

variable {R I J}

theorem least [Fintype α] (h : grows R I) :
    ∃ S a, core R I S a := by
  let U := (Finset.univ : Finset (Finset α)).filter (fun a => ∃ S, basis R I S a)
  have empty : basis R I ∅ ∅ :=
    ⟨by simp,le_rfl,fun _ _ => Finset.empty_subset _⟩
  have v : U.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,∅,empty⟩⟩
  obtain ⟨a,m,maximal⟩ := Finset.exists_max_image U Finset.card v
  obtain ⟨S,t⟩ := (Finset.mem_filter.mp m).2
  refine ⟨S,a,t,?_⟩
  intro r hr
  by_contra fail
  obtain ⟨x,fresh,implies⟩ := h r hr a fail
  have step : basis R I (insert r S) (insert x a) := by
    refine ⟨?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|inS
      · exact hr
      · exact t.1 y inS
    · rw [Finset.card_insert_of_notMem fresh]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ t.2.1)
    · intro b ok
      have sub : a ⊆ b := t.2.2 b (fun z l => ok z (Finset.mem_insert_of_mem l))
      exact Finset.insert_subset (implies b sub (ok r (Finset.mem_insert_self _ _))) sub
  have wrong := maximal (insert x a)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,insert r S,step⟩)
  rw [Finset.card_insert_of_notMem fresh] at wrong
  exact Nat.not_succ_le_self _ wrong

variable {S : Finset ρ} {a : Finset α}

theorem agree (h : core R I S a) (g : down R J) :
    solves R I J ↔ ∀ r∈J, R r a := by
  constructor
  · rintro ⟨b,t⟩ r hr
    have sub := h.1.2.2 b fun u m => t u (.inl (h.1.1 u m))
    exact g r hr _ _ sub (t r (.inr hr))
  · intro t
    exact ⟨a,fun r p => p.elim (h.2 r) (t r)⟩

/-- Different solutions may be used for different prohibitions.
Only the positive support S has to be tested with each one. -/
theorem exchange (h : core R I S a) (g : down R J) :
    solves R I J ↔ ∀ r∈J, ∃ b, obey R S b ∧ R r b := by
  constructor
  · rintro ⟨b,t⟩ r hr
    exact ⟨b,fun u m => t u (.inl (h.1.1 u m)),t r (.inr hr)⟩
  · intro localTests
    apply (agree h g).mpr
    intro r hr
    obtain ⟨b,yes,p⟩ := localTests r hr
    exact g _ hr _ _ (h.1.2.2 _ yes) p

/-- Choose the same positive rows before the set of prohibitions. -/
theorem universal [Fintype α] (h : grows R I) :
    ∃ S a, core R I S a ∧ S.card≤Fintype.card α ∧
      ∀ J, down R J → (solves R I J ↔ ∀ r∈J, ∃ b, obey R S b ∧ R r b) := by
  obtain ⟨S,a,h⟩ := least h
  exact ⟨S,a,h,h.1.2.1.trans (Finset.card_le_univ _),fun _ g => exchange h g⟩

def samples (R : ρ → Finset α → Prop) (U : Set ρ) (n : ℕ) :=
  ∀ T : Finset ρ, (∀ r∈T, r∈U) → T.card≤n → ∃ b, obey R T b

theorem helly [Fintype α] (h : grows R I) (g : down R J) :
    solves R I J ↔ samples R (I∪J) (Fintype.card α+1) := by
  constructor
  · exact fun ⟨b,t⟩ T ok _ => ⟨b,fun r m => t r (ok r m)⟩
  · intro all
    obtain ⟨S,a,t,l,_⟩ := universal h
    apply (exchange t g).mpr
    intro r hr
    have subset : ∀ y ∈ insert r S, y∈I∪J := by
      intro y m
      rcases Finset.mem_insert.mp m with rfl|s
      · exact .inr hr
      · exact .inl (t.1.1 _ s)
    obtain ⟨b,v⟩ := all (insert r S) subset
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ l))
    exact ⟨b,fun i m => v i (Finset.mem_insert_of_mem m),v _ (Finset.mem_insert_self _ _)⟩

/-- An unsatisfiable packet has a concrete obstruction with only
one prohibition and at most one positive forcing row per label. -/
theorem obstruction [Fintype α] (h : grows R I) (g : down R J) (no : ¬solves R I J) :
    ∃ S a, core R I S a ∧ S.card≤Fintype.card α ∧
    ∃ r∈J, ¬R r a ∧ ∀ b, obey R S b → ¬R r b := by
  obtain ⟨S,a,t,l,_⟩ := universal h
  have e := mt (agree t g).mpr no
  push Not at e
  obtain ⟨r,m,n⟩ := e
  exact ⟨S,a,t,l,r,m,n,fun b u p => n (g r m _ _ (t.1.2.2 _ u) p)⟩

end
end CoastlineQ.Quant.Horn
#print axioms CoastlineQ.Quant.Horn.universal
#print axioms CoastlineQ.Quant.Horn.helly
#print axioms CoastlineQ.Quant.Horn.obstruction
