import VLFinalComparison

/-!
Charge only a specified subset of the common-witness requirements.
Every one of these rows forces a separate dimension, and the bound
can be reached on any prescribed finite board by a globally correct
FP answer function. The FP program is allowed to depend on the board.
-/
namespace VerifierLift.Known
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Loop (name H Prow live indicator)
open Shores (span)
variable {m : ℕ} {x y a : Word} {f : Word → Word}

abbrev ID (m : ℕ) := Fin (2^m)
def cellAt (y : Word) (i : ID m) := probe y (tags m i) true
def compulsory (f : Word → Word) (y : Word) (D : Finset (ID m)) :=
  ∀ i ∈ D, B y (cellAt y i) (f (pair y (cellAt y i)))

theorem marked (D : Finset (ID m))
    (h : compulsory f (Anchor.board (m+2) x) D) :
    D.card ≤ debt f (Anchor.board (m+2) x) := by
  let y := Anchor.board (m+2) x
  let t := fun i : ↥D => tags m i.val
  let r := fun i => probe y (t i) true
  let w := fun i => probe y (t i) false
  have len (i) : (t i).length=m := Nat.length_toBitsLE _ _
  have inj : Function.Injective t := fun _ _ e =>
    Subtype.ext (distinct (m:=m) (n:=2^m) le_rfl e)
  have ok (i) (b) : eligible y (probe y (t i) b) := allowed _ (len i) b
  have miss (i j : ↥D) (b : Bool) :
      ¬Prow y (f (pair y (r i))) (probe y (t j) b) := by
    have p : f (pair y (r i)) ≤ earlier (r i) := (h i.val i.property).2.2.2
    exact fun u => not_lt_of_ge (u.2.2.trans p) (first_lower y (t i) (t j) b)
  rw [← Fintype.card_coe]
  apply Anchor.minor (restricted f y) (name y ∘ r) (name y ∘ r) (name y ∘ w)
  intro i j
  simp only [Function.comp_apply,r,w]
  rw [selected _ (ok i true) _ (ok j true).1.1.1,selected _ (ok i true) _ (ok j false).1.1.1]
  have e := signal y ((len i).trans (len j).symm) (ok i true).1 (fun b => (ok j b).1)
  simp only [inj.eq_iff] at e
  have z (b) : indicator (Prow y (f (pair y (probe y (t i) true))) (probe y (t j) b))=0 :=
    ite_eq_right (miss i j b)
  rw [z,z,← e];ring

def wanted (T : Finset Word) (z : Word) :=
  if pairSnd z ∈ T then earlier (pairSnd z) else Loop.perm (pairFst z) (pairSnd z)

theorem perfect (y a : Word) (h : eligible y a) : A y a (Loop.perm y a) := by
  have e := h.2
  rw [Loop.row] at e
  refine ⟨h,?_⟩
  rw [Loop.row]
  exact Loop.explicit ((Loop.public_answer _ _).mp ⟨_,e⟩)

theorem correct_wanted (T : Finset Word) : correct (wanted T) := by
  intro y a h
  rw [wanted,pairFst_pair,pairSnd_pair]
  split
  · have k := (answer y a h).1
    rwa [reply,pairSnd_pair] at k
  · exact perfect _ _ h

def cutoff (N : ℕ) := 2*N+2+(2*N+6)

theorem finite (T : Finset Word) (N : ℕ) :
    ∃ f ∈ FP, correct f ∧ ∀ y : Word, y.length≤N → ∀ a : Word, a.length=span y →
      f (pair y a) = if a∈T then earlier a else Loop.perm y a := by
  let L := cutoff N
  let f := fun z : Word => if z.length≤L then wanted T (z.take L) else reply z
  have bounded := mem_FP_of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const L))
    (L:=L) (fun _ => List.length_take_le _ _) (wanted T)
  have fp : f∈FP := (FPPred.le (UnaryFn.length id_mem_FP) (UnaryFn.const L)).ite_mem_FP
    bounded public_fp
  have inside (z : Word) (h : z.length≤L) : f z=wanted T z := by
    unfold f
    rw [ite_eq_left h,List.take_of_length_le h]
  refine ⟨f,fp,fun y a h => ?_,fun y hy a ha => ?_⟩
  · by_cases small : (pair y a).length≤L
    · rw [inside _ small]
      exact correct_wanted T _ _ h
    · change A y a (if _ then _ else _)
      rw [ite_eq_right small]
      exact (answer y a h).1
  · have le : (pair y a).length ≤ L := by rw [pair_length,ha,span];unfold L cutoff;omega
    rw [inside _ le,wanted,pairFst_pair,pairSnd_pair]

theorem ceiling (T : Finset Word)
    (agree : ∀ a : Word, a.length=span y → a ∉ T → f (pair y a) = Loop.perm y a) :
    debt f y ≤ T.card := by
  refine (Matrix.rank_le_card_of_support_subset _ (T.image (name y)) ?_).trans Finset.card_image_le
  rw [Function.support_subset_iff']
  intro i no
  funext j
  change restricted f y i j=0
  by_cases h : Loop.inside y i ∧ Loop.inside y j
  · obtain ⟨⟨a,ha,rfl⟩,⟨w,hw,rfl⟩⟩ := h
    have out : a ∉ T := fun mem => no (Finset.mem_image_of_mem _ mem)
    rw [restricted,Matrix.of_apply,Loop.charged_entries _ ha hw,agree _ ha out,Loop.row]
    simp
  · simp [restricted,Loop.errors,Loop.square,h]

theorem sharp (x : Word) (D : Finset (ID m)) :
    let y := Anchor.board (m+2) x
    ∃ f ∈ FP, correct f ∧ compulsory f y D ∧ debt f y=D.card := by
  let y := Anchor.board (m+2) x
  let T := D.image (cellAt y)
  obtain ⟨f,hf,c,ok⟩ := finite T y.length
  have law := ok y le_rfl
  have h : compulsory f y D := by
    intro i mem
    have a : eligible y (cellAt y i) := allowed _ (Nat.length_toBitsLE _ _) _
    rw [law _ a.1.1.1,ite_eq_left (show cellAt y i ∈ T from Finset.mem_image_of_mem _ mem)]
    have h' := (answer y _ a).2
    rwa [reply,pairSnd_pair] at h'
  have cap : debt f y ≤ T.card := ceiling T (fun a ha no => by rw [law a ha,ite_eq_right no])
  exact ⟨f,hf,c,h,le_antisymm (cap.trans Finset.card_image_le) (marked D h)⟩

theorem any_finite_length (N : ℕ) :
    ∃ f ∈ FP, correct f ∧ ∀ y : Word, y.length≤N → debt f y=0 ∧ ∀ t, Fault.Low t f y := by
  obtain ⟨f,hf,c,ok⟩ := finite ∅ N
  refine ⟨f,hf,c,fun y h => ?_⟩
  have bound : debt f y ≤ (∅ : Finset Word).card := ceiling _ (fun a ha no => by
    rw [ok y h a ha,ite_eq_right no])
  have z : debt f y=0 := Nat.eq_zero_of_le_zero bound
  exact ⟨z,fun t => Fault.base t z⟩

end
end VerifierLift.Known
