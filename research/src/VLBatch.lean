import VLUniformRange

/-!
Keep the source itself as a fourth independent leg. A paid width-r
piece now needs r four-factor products shared by the whole batch.
Reindexing only the source port copies every admissible joint bill.
-/
namespace VerifierLift.Batch
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open DefectTensor (Axis)
open VerifierLift.Range (R)
variable {X Y I W : Type} {a b q r : ℕ}

/-- The port X is separated even from the witness port W. -/
def Four (T : Tensor I (X × W)) (r : ℕ) : Prop :=
  ∃ (s : Fin r → X → ℝ) (x y : Fin r → I → ℝ) (w : Fin r → W → ℝ),
    T = ∑ i, pureT (x i) (y i) (fun z => s i z.1 * w i z.2)

def Split {T : Tensor I (X × W)} (p : Bill T) :=
  ∀ i, Four (p.parts i).val (p.parts i).width

def Charged (T : Tensor I (X × W)) (q a b : ℕ) :=
  ∃ p : Joint T, p.precise q ∧ p.first.price q = a ∧ p.second.price q = b ∧
    Split p.first ∧ Split p.second

def change (f : Y → X) : Y × W → X × W := fun z => (f z.1,z.2)

theorem Four.read {T : Tensor I (X × W)} (h : Four T r) (f : Y → X) :
    Four (pull (change f) T) r := by
  obtain ⟨s,x,y,w,rfl⟩ := h
  refine ⟨fun i => s i ∘ f,x,y,w,?_⟩
  funext z
  rw [pull,Finset.sum_apply,Finset.sum_apply]
  rfl

theorem Charged.read {T : Tensor I (X × W)} (h : Charged T q a b) (f : Y → X) :
    Charged (pull (change f) T) q a b := by
  obtain ⟨p,precise,c,d,first,second⟩ := h
  exact ⟨p.pullback (change f),(p.keeps (change f) precise).1,c,d,
    fun i => (first i).read f,fun i => (second i).read f⟩

def panel (L : ℕ) (V : Source.Word → Source.Word → Prop) :
    Tensor Carrier (Axis L × Choice (Tables.Index L)) :=
  fun z => Range.atLength L V (List.ofFn z.1) z.2

theorem substitutions (L : ℕ) :
    ∃ f g : Axis L → Axis L,
    panel L ThreeSAT.Witness = pull (change f) (panel L R) ∧
    panel L R = pull (change g) (panel L ThreeSAT.Witness) := by
  have left (x : Axis L) : ∃ y : Axis L, Range.Copy (List.ofFn x) (List.ofFn y) := by
    obtain ⟨z,h⟩ := Range.covers (List.ofFn x)
    obtain ⟨y,eq⟩ := Area.recode z (h.1.trans List.length_ofFn)
    exact ⟨y,eq.symm ▸ h⟩
  have right (y : Axis L) : ∃ x : Axis L, Range.Copy (List.ofFn x) (List.ofFn y) := by
    have h := Range.back_copy (List.ofFn y)
    obtain ⟨x,eq⟩ := Area.recode _ (h.1.symm.trans List.length_ofFn)
    exact ⟨x,eq.symm ▸ h⟩
  choose f hf using left
  choose g hg using right
  exact ⟨f,g,funext fun z => congrFun (Range.identical (hf z.1) L).symm z.2,
    funext fun z => congrFun (Range.identical (hg z.1) L) z.2⟩

/-- One scale, one shared replacement on ALL original source words.
The ordered pair of costs survives, not just its sum or its optimum. -/
theorem simultaneous (L : ℕ) :
    (∀ r, Four (panel L ThreeSAT.Witness) r ↔ Four (panel L R) r) ∧
    (∀ q a b, Charged (panel L ThreeSAT.Witness) q a b ↔ Charged (panel L R) q a b) := by
  obtain ⟨f,g,h,k⟩ := substitutions L
  constructor
  · intro r
    exact ⟨fun p => k.symm ▸ p.read g,fun p => h.symm ▸ p.read f⟩
  · intro q a b
    exact ⟨fun p => k.symm ▸ p.read g,fun p => h.symm ▸ p.read f⟩

end
end VerifierLift.Batch
