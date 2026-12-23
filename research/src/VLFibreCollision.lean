import VLFibreReturn
import VLSeven

/-!
A fixed alphabet loses the original question even when one includes
the full public table copy. Both questions in the forced collision
are positive, admit exactly the same witnesses, and have identical
prefix answers. A single explicit FP program solves this whole family.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open PNP.TriangleSimulation (signature)
variable {m q : ℕ}

def alternating (x : Word) := (List.range x.length).map alt

theorem alternating_fp : alternating ∈ FP := by
  have bit := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  apply bitwise_mem_FP (UnaryFn.length id_mem_FP).mem_FP bit.flag_mem_FP
  intro x i
  simp only [pairSnd_pair,List.length_replicate,alt]

theorem solves {x : Word} (h : x ∈ sourceSet m) :
    ThreeSAT.Witness x (alternating x) := by
  apply (h.2 _).mpr
  refine ⟨by simp [alternating,h.1],fun i => ?_⟩
  have le : i.val < x.length := by rw [h.1,len];omega
  simp [Assignment.get,alternating,le]

theorem prices {x : Word} (h : x ∈ sourceSet m) (miss : x ∉ Range.D) (hq : 7 ≤ q) :
    IsLeast {k | Pay (Source.allSlices x) q k} (q*20) ∧
    IsLeast {k | Pay (tensor (Range.locally x)) q k} (q*19) := by
  have sat : x ∈ ThreeSAT.language := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,solves h⟩
  have first := seven (Source.verify x) hq
  rw [Source.value,ite_eq_left sat] at first
  have second := seven (Range.locally x) hq
  rw [optimum,flag,← Range.selected,ite_eq_right miss] at second
  exact ⟨first,second⟩

theorem collision {Y : Type} [Fintype Y] (big : 41 ≤ m) (odd : m%2=1)
    (small : Fintype.card Y + 1 < 3^m) (g : Word → Word)
    (ok : ∀ x ∈ sourceSet m, Range.Copy x (g x)) (tag : Word → Y) :
    ∃ x ∈ sourceSet m, ∃ y ∈ sourceSet m,
      x ≠ y ∧ x ∉ Range.D ∧ y ∉ Range.D ∧ g x = g y ∧ tag x = tag y := by
  let emit := fun x => if x ∈ Range.D then (x,none) else (g x,some (tag x))
  have copies (x) (h : x ∈ sourceSet m) : Range.Copy x (emit x).1 := by
    by_cases e : x ∈ Range.D
    · simpa only [emit,ite_eq_left e] using (copy_class h).mpr ((targets x).mpr ⟨h,e⟩)
    · simpa only [emit,ite_eq_right e] using ok x h
  have no : ¬ Set.InjOn emit (sourceSet m) := by
    intro inj
    have low := pressure big odd emit copies inj
    rw [Fintype.card_option] at low
    exact (not_lt_of_ge low) small
  unfold Set.InjOn at no
  push Not at no
  obtain ⟨x,hx,y,hy,same,diff⟩ := no
  refine ⟨x,hx,y,hy,diff,?_⟩
  by_cases a : x ∈ Range.D <;> by_cases b : y ∈ Range.D <;>
    simp [emit,a,b,diff] at same ⊢
  exact same

theorem limit {Y : Type} [Fintype Y] (g : Word → Word) (ok : ∀ x, Range.Copy x (g x))
    (tag : Word → Y) (B : ℕ) :
    ∃ x y : Word, B < x.length ∧ x.length = y.length ∧
      x ≠ y ∧ x ∉ Range.D ∧ y ∉ Range.D ∧ g x = g y ∧ tag x = tag y ∧
      ThreeSAT.Witness x (alternating x) ∧ ThreeSAT.Witness y (alternating y) ∧
      (∀ w, ThreeSAT.Witness x w ↔ ThreeSAT.Witness y w) ∧
      (∀ p, PNP.PrefixLanguage.Live x p ↔ PNP.PrefixLanguage.Live y p) ∧
      (∀ q ≥ 7, IsLeast {k | Pay (Source.allSlices x) q k} (q*20) ∧
        IsLeast {k | Pay (tensor (Range.locally x)) q k} (q*19)) := by
  let m := 2*(B+Fintype.card Y)+41
  have small : Fintype.card Y+1 < 3^m :=
    (show Fintype.card Y+1 ≤ m by unfold m;omega).trans_lt
      (m.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m))
  obtain ⟨x,hx,y,hy,diff,a,b,e,f⟩ :=
    collision (by unfold m;omega : 41 ≤ m) (by unfold m;omega) small g (fun x _ => ok x) tag
  have same (w) := (hx.2 w).trans (hy.2 w).symm
  refine ⟨x,y,by rw [hx.1,len];unfold m;omega,hx.1.trans hy.1.symm,
    diff,a,b,e,f,solves hx,solves hy,same,?_,fun q h => prices hx a h⟩
  intro p
  simp only [PNP.PrefixLanguage.Live,same]

/-- Even keeping a signature at a freely chosen prefix plus the
copied word cannot restore the original question. Correctness at
all common prefixes is entirely consistent with this collision. -/
theorem on_reader (reader : PNP.Transfer.Reader) (corr : PNP.Transfer.Correct reader)
    (g : Word → Word) (ok : ∀ x, Range.Copy x (g x)) (prefixOf : Word → Word) (B : ℕ) :
    ∃ x y : Word, B < x.length ∧ x.length = y.length ∧ x≠y ∧ g x=g y ∧
      signature reader.level (pair x (prefixOf x)) =
        signature reader.level (pair y (prefixOf y)) ∧
      ThreeSAT.Witness x (alternating x) ∧ ThreeSAT.Witness y (alternating y) ∧
      ∀ p, reader.answers x p = reader.answers y p := by
  obtain ⟨alphabet,bounded⟩ := PNP.Transfer.bounded_observations reader
  let tag := fun x : Word => (⟨signature reader.level (pair x (prefixOf x)),
    List.mem_toFinset.mpr (bounded x (prefixOf x))⟩ : ↥alphabet.toFinset)
  obtain ⟨x,y,gt,eq,ne,_,_,same,lab,tx,ty,_,live,_⟩ := limit g ok tag B
  refine ⟨x,y,gt,eq,ne,same,congrArg Subtype.val lab,tx,ty,fun p => ?_⟩
  exact Bool.eq_iff_iff.mpr ((corr x p).trans ((live p).trans (corr y p).symm))

/-- A direct consequence for the SAME original Supply, without a
second reader or any use of the admitted transfer. -/
theorem on_supply (src : PNP.Weaving.Supply) :
    ∃ g ∈ FP, (∀ x, Range.Copy x (g x)) ∧
    ∀ (probe : Word → Word) (B : ℕ), ∃ x y : Word,
      B < x.length ∧ x.length=y.length ∧ x≠y ∧ g x=g y ∧
      signature src.reader.level (pair x (probe x)) =
        signature src.reader.level (pair y (probe y)) ∧
      ThreeSAT.Witness x (alternating x) ∧ ThreeSAT.Witness y (alternating y) ∧
      ∀ p, src.reader.answers x p = src.reader.answers y p := by
  have uniform : Range.Uniform := by
    by_contra miss
    exact (PNP.ArithmeticTransfer.source_iff_no_supply.mp (Range.original.mpr miss)) ⟨src⟩
  obtain ⟨g,h,ok⟩ := uniform
  exact ⟨g,h,ok,on_reader src.reader src.correct g ok⟩

end
end VerifierLift.Fibre
