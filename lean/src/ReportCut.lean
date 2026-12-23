import OriginalReturn

/-! # What has to vanish: a relation on the original joint report

A deck has eight public queries. For any decoder its integer contrast
is a linear function of the signed report histogram. The proof is
conditional on the actual truth semantics and the checked histogram
identity. It does not assert an unbounded supply of certificates.
-/
namespace ReportCut
open LivePairs CheckedMenu MeetResidual OriginalReturn FullExterior Filter
open scoped Classical
noncomputable section

abbrev Deck := Fin 8 → Query

def contrast (g : Query → Int) (p : Deck) :=
  (g (p 4) + g (p 5) + g (p 6) + g (p 7)) - (g (p 0) + g (p 1) + g (p 2) + g (p 3))

def truth (q : Query) := bit (decide (yes q))

def carries (p : Deck) (l : Bool) :=
  truth (p 0) = bit l ∧ truth (p 1) = bit l ∧ truth (p 2) = bit l ∧ truth (p 3) = 1 ∧
  truth (p 4) = 1 ∧ truth (p 5) = bit l ∧ truth (p 6) = bit l ∧ truth (p 7) = 1

theorem value {p : Deck} {l : Bool} (e : carries p l) : contrast truth p = 1 - bit l := by
  obtain ⟨a,b,c,d,f,g,h,i⟩ := e
  rw [contrast,a,b,c,d,f,g,h,i];exact odd l

/-- If observed signed class counts cancel, no decoder (linear or not)
can match the true contrast. The four underlying 8-tuples need not agree. -/
theorem rectangle {I : Type} (report : Query → I) (p q r s : Deck)
    (P : carries p false) (Q : carries q false) (R : carries r false) (S : carries s true)
    (zero : ∀ d : I → Int, contrast (d ∘ report) p + contrast (d ∘ report) r =
        contrast (d ∘ report) q + contrast (d ∘ report) s) :
    ¬ ∃ d : I → Int, truth = d ∘ report := by
  rintro ⟨d,eq⟩
  have v := zero d
  rw [← eq,value P,value R,value Q,value S] at v
  exact (by decide : ¬ ((1:Int)-bit false + (1-bit false) = (1-bit false) + (1-bit true))) v

/-- An original yes/no collision follows; it is not the equality of two
program descriptions or of two entire decks. -/
theorem extract {I : Type} (report : Query → I) (p q r s : Deck)
    (P : carries p false) (Q : carries q false) (R : carries r false) (S : carries s true)
    (zero : ∀ d : I → Int, contrast (d ∘ report) p + contrast (d ∘ report) r =
        contrast (d ∘ report) q + contrast (d ∘ report) s) :
    ∃ a b : Query, yes a ∧ ¬yes b ∧ report a = report b := by
  by_contra none
  let d := fun i : I => bit (decide (∃ a : Query, yes a ∧ report a = i))
  apply rectangle report p q r s P Q R S zero
  refine ⟨d,funext fun v => ?_⟩
  have h : yes v ↔ ∃ a : Query, yes a ∧ report a = report v := by
    constructor
    · exact fun e => ⟨v,e,rfl⟩
    · rintro ⟨a,y,eq⟩;by_contra no;exact none ⟨a,v,y,no,eq⟩
  exact congrArg bit (decide_eq_decide.mpr h)

/-- One live prefix is enough to refute every candidate in a whole menu
whose checked return factors through the common report. -/
theorem actual_batch {I : Type} {report : Query → I} (S : Finset Program)
    (absorbed : ∀ f ∈ S, ∀ a b, report a=report b → (good f a ↔ good f b))
    {a b : Query} (positive : yes a) (negative : ¬yes b) (same : report a=report b) :
    ∃ w, Follow.Ext a w ∧ ∀ x, EightWitness.mark S a w x := by
  obtain ⟨w,e⟩ := positive
  refine ⟨w,e,fun x => (EightWitness.operational _ _ _ _).mpr ⟨?_,e⟩⟩
  exact fun f hf ok => negative (sound f b ((absorbed f hf a b same).mp ok))
end
end ReportCut
#check ReportCut.extract
#check ReportCut.actual_batch
#print axioms ReportCut.value
#print axioms ReportCut.rectangle
#print axioms ReportCut.extract
#print axioms ReportCut.actual_batch
