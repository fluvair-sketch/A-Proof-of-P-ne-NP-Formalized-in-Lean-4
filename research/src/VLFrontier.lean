import VLBank

/-!
An exact frontier for the normalized three-row comparison. The
programs selecting the three words are fixed first. Tags and signed
coefficients may even depend on the whole instance without a time
bound. The price here is coefficient variation, NOT Replay.price.
-/
namespace VerifierLift.Bank
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word Domain)
open VerifierLift.Triple
variable {q : ℕ} {x y : Word}

structure Route where
  word : Word → Word
  fast : word ∈ FP
  size : ∀ x, (word x).length = x.length

def direct : Route := ⟨id,id_mem_FP,fun _ => rfl⟩

def Discount (q : ℕ) (f g h : Route) (x : Word) : Prop :=
  ∃ (i j k : Tag) (a b c : ℝ), a+b+c = 1 ∧ variation a b c < 3-4*error q ∧
    Close q (goal x) (row x (f.word x) i) (row x (g.word x) j)
      (row x (h.word x) k) a b c

def Below (q : ℕ) : Prop := ∃ f g h : Route, ∀ x, Discount q f g h x

/-- On an affirmative instance, equality with a bank row gives a
genuine witness for the original word. An auxiliary marker cannot
be substituted for that witness. -/
theorem obtain_witness {t : Tag} (size : y.length = x.length)
    (h : wanted x = bank x y t) (yes : x ∈ ThreeSAT.language) :
    ThreeSAT.Witness x (Range.pick y) := by
  have marker : ¬bank x y t none := by rw [← h];exact id
  cases t with
  | full => exact False.elim (marker trivial)
  | checked => exact False.elim (marker trivial)
  | main =>
    have all (w : Domain x) : ThreeSAT.Witness x w.val ↔ Range.R y w.val :=
      Iff.of_eq (congrFun h (some w))
    obtain ⟨w,hw⟩ := (Source.live x).mpr yes
    have easy := ((all w).mp hw).1
    have len : (Range.pick y).length ≤ x.length+1 := by
      rw [← size]
      exact ThreeSAT.witness_length_le _ _ easy
    exact (all ⟨Range.pick y,mem_keySet.mpr ⟨len,trivial⟩⟩).mpr ((Range.pick_valid _).mpr easy)

def positive (f : Route) (x : Word) := ThreeSAT.Witness x (Range.pick (f.word x))

theorem hit {f g h : Route} (hq : 3 ≤ q) (bill : Discount q f g h x)
    (yes : x ∈ ThreeSAT.language) : positive f x ∨ positive g x ∨ positive h x := by
  obtain ⟨i,j,k,a,b,c,norm,lo,acc⟩ := bill
  rcases Triple.strict hq norm lo acc with one|two|three
  · exact Or.inl (obtain_witness (f.size x) one yes)
  · exact Or.inr (Or.inl (obtain_witness (g.size x) two yes))
  · exact Or.inr (Or.inr (obtain_witness (h.size x) three yes))

theorem quick (f : Route) : FPPred (positive f) := by
  have test : FPPred (fun z => z ∈ pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (test.comp (mem_FP_pair id_mem_FP (mem_FP_comp f.fast Range.fp))).of_iff
    fun x => mem_pairLang_pair ThreeSAT.Witness x (Range.pick (f.word x))

theorem sound {f : Route} (h : positive f x) : x ∈ ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩

theorem collapse (hq : 3 ≤ q) (discount : Below q) : P = NP := by
  obtain ⟨f,g,h,all⟩ := discount
  apply ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply ((quick f).or ((quick g).or (quick h))).of_iff
  intro x
  exact ⟨fun o => o.elim sound (fun p => p.elim sound sound),hit hq (all x)⟩

theorem one_route (eq : P = NP) :
    ∃ f : Route, ∀ x, wanted x = bank x (f.word x) .main := by
  obtain ⟨g,fg,same⟩ := Range.uniform_iff.mpr eq
  refine ⟨⟨g,fg,fun x => (same x).1⟩,fun x => ?_⟩
  funext w
  cases w with
  | none => rfl
  | some a => exact propext ((same x).2 a.val).symm

theorem below_iff (hq : 3 ≤ q) : Below q ↔ P = NP := by
  refine ⟨collapse hq,fun eq => ?_⟩
  obtain ⟨f,works⟩ := one_route eq
  refine ⟨f,direct,direct,fun x => ⟨.main,.full,.checked,1,0,0,by norm_num,?_,?_⟩⟩
  · norm_num [variation]
    linarith [(small hq).2]
  · intro w i j
    refine ⟨0,?_⟩
    simp only [goal,row,works x,one_mul,zero_mul,add_zero,sub_self,Int.cast_zero,
      mul_zero,sub_zero,abs_zero]
    exact (small hq).1.le

/-- The direct routes attain the critical value on every word.
Whether strict improvement is impossible for every triple is exactly
the open question. -/
theorem frontier (hq : 3 ≤ q) :
    (∀ x, ∃ a b c : ℝ, a+b+c=1 ∧ variation a b c=3-4*error q ∧
      Grid (2^q) 1 a ∧ Grid (2^q) 1 b ∧ Grid (2^q) 1 c ∧
      Close q (goal x) (row x x .main) (row x x .full) (row x x .checked) a b c) ∧
    (Below q ↔ P = NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ f g h : Route, ∃ x, ¬ Discount q f g h x) := by
  refine ⟨fun x => ?_,below_iff hq,?_⟩
  · obtain ⟨norm,v,acc⟩ := boundary hq x
    exact ⟨_,_,_,norm,v,(dyadic_boundary q).1,(dyadic_boundary q).1,(dyadic_boundary q).2,acc⟩
  · rw [BarrierRoundTrip.Positive.Lap.r1_strength,Ne,← below_iff hq]
    simp only [Below,not_exists,not_forall]

/-- This is conditional on failure of the three checked candidate
words on this one input, not a universal hardness hypothesis. -/
theorem full_if_missed (hq : 3 ≤ q) (yes : x ∈ ThreeSAT.language)
    {f g h : Route} (no : ¬(positive f x ∨ positive g x ∨ positive h x)) :
    ¬ Discount q f g h x := fun low => no (hit hq low yes)

end
end VerifierLift.Bank
