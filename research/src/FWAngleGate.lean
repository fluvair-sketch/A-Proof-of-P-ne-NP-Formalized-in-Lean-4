import FWAngle

/-! A mixed square is necessary to avoid an actual refusal in Plain.price.
    This result does not identify a physical head trace with a paid row.
    It relates the old query and the two fourth-position requests by truth. -/
namespace FinalWeave.Angle
open Complexity Complexity.TM
open KnotRoundTrip.Next
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.OriginCut.Press.Shared
open BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open Binary (code)
open scoped Classical
noncomputable section

variable {E b k : ℕ}
variable (g : W → W) (d : W → W → Bool)
def refuse (x y : Input E) := d (code x y) (Shores.repeated (code x y) false)
def charge (x : Input E) := Plain.price (code x x) (g (code x x)) (d (code x x))

def flat (x z : Input E) :=
  ∀ y y' : Input E,
    (refuse d x y ^^ refuse d z y) = (refuse d x y' ^^ refuse d z y')

theorem xor_flat (x z : Input E) (a c : Bool) (B : Input E → Bool)
    (hx : ∀ y, refuse d x y = (a ^^ B y))
    (hz : ∀ y, refuse d z y = (c ^^ B y)) : flat d x z := by
  intro y y'
  rw [hx,hz,hx,hz]
  exact (by decide : ∀ u v i j : Bool,
    ((u ^^ i) ^^ (v ^^ i))=((u ^^ j) ^^ (v ^^ j))) _ _ _ _

theorem third (big : 2≤E) (x z : Input E) : ∃ y, x ≠ y ∧ z ≠ y := by
  by_contra! none
  have sub : (Finset.univ : Finset (Input E)) ⊆ {x,z} := by
    intro i _
    by_cases e : x=i
    · exact Finset.mem_insert.mpr (.inl e.symm)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (none i e).symm))
  have le := (Finset.card_le_card sub).trans Finset.card_le_two
  simp only [Input,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
  have lt : 2<2^E := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) big)
  exact lt.not_ge le

variable {g d}
variable (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x))

include built safe in
theorem negative (x y : Input E) (diff : x≠y) : refuse d x y=true := by
  apply Bool.eq_true_of_not_eq_false
  intro nope
  have p : Shores.repeated (code x y) false ∈ Thread.ports (code x y) :=
    Thread.allowed.mpr List.length_replicate
  exact diff ((typed x y).mp ((Plain.zero_live (built _)).mp (safe _ _ p nope)))

include built in
theorem gap (x : Input E) (miss : refuse d x x=true) : 3≤charge g d x := by
  have p : Shores.repeated (code x x) false ∈ Thread.ports (code x x) :=
    Thread.allowed.mpr List.length_replicate
  have e : (Plain.discarded (code x x) (g (code x x)) (d (code x x))).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨p,miss,(Plain.zero_live (built _)).mpr ((typed x x).mpr rfl)⟩⟩
  have h := Finset.card_pos.mpr e
  rw [charge,Plain.amount (built _)]
  omega

include built safe in
theorem refuse_of_flat (big : 2≤E) (x z : Input E) (diff : x ≠ z)
    (law : flat d x z) : refuse d x x=true := by
  obtain ⟨y,l,r⟩ := third big x z
  have p := law x y
  rw [negative built safe _ _ diff.symm,negative built safe _ _ l,negative built safe _ _ r] at p
  cases h : refuse d x x <;> simp [h] at p ⊢

/- Same history for every old corner. If there is no defect at x, the
    responses on the four actual ports make an odd square. -/
include built safe in
theorem fork (big : 2≤E) (M : TM k) (t : ℕ) (x z u v : Input E)
    (diff : x ≠ z) (h : Motion.history M (word x u) (word z v) t) :
    (∀ y, Motion.history M (word x u) (word x y) t ∧
      Motion.history M (word x u) (word z y) t) ∧
    (3≤charge g d x ∨
      ∃ y : Input E, x ≠ y ∧ z ≠ y ∧
        refuse d x x=false ∧ refuse d z x=true ∧
        refuse d x y=true ∧ refuse d z y=true ∧ ¬flat d x z ∧
        ∀ dir, Live (Four.output dir (Fourth.middle (code x x))) (Four.label false true) ∧
          ¬Live (Four.output dir (Fourth.middle (code z x))) (Four.label false true) ∧
          ¬Live (Four.output dir (Fourth.middle (code x y))) (Four.label false true) ∧
          ¬Live (Four.output dir (Fourth.middle (code z y))) (Four.label false true)) := by
  refine ⟨strip M t x z u v diff h,?_⟩
  by_cases miss : refuse d x x=true
  · exact .inl (gap built x miss)
  obtain ⟨y,l,r⟩ := third big x z
  exact .inr ⟨y,l,r,Bool.eq_false_iff.mpr miss,
    negative built safe z x diff.symm,negative built safe x y l,negative built safe z y r,
    fun eq => miss (refuse_of_flat built safe big x z diff eq),
    fun dir => ⟨(fourth dir x x).mpr rfl,mt (fourth dir z x).mp diff.symm,
      mt (fourth dir x y).mp l,mt (fourth dir z y).mp r⟩⟩

def flatRows (d : W → W → Bool) (tag : Input E → Input b) :=
  ∀ x z, tag x=tag z → flat d x z

def defects (g : W → W) (d : W → W → Bool) (E : ℕ) :=
  Finset.univ.filter (fun x : Input E => 3≤charge g d x)

/- Count different yes inputs. Do not add their costs on a single page. -/
include built safe in
theorem many_gaps (big : 2≤E) (small : b<E)
    (tag : Input E → Input b) (law : flatRows d tag) :
    2^E - 2^b + 1 ≤ (defects g d E).card := by
  have unique (x z : Input E) (good : x ∉ defects g d E) (eq : tag x=tag z) : x=z := by
    by_contra ne
    exact good (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      gap built _ (refuse_of_flat built safe big x z ne (law _ _ eq))⟩)
  have few : 2^b<2^E := Nat.pow_lt_pow_right (by decide) small
  have dup : ¬Function.Injective tag := by
    intro inj
    have h := Fintype.card_le_of_injective _ inj
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
    exact few.not_ge h
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨x,z,eq,ne⟩ := dup
  let A := (defects g d E)ᶜ
  have out : x ∉ A := fun h => ne (unique x z (Finset.mem_compl.mp h) eq)
  have inj : Set.InjOn tag (↑(insert x A) : Set (Input E)) := by
    intro i hi j hj same
    rcases Finset.mem_insert.mp hi with rfl|ai
    · rcases Finset.mem_insert.mp hj with rfl|aj
      · rfl
      exact (unique _ _ (Finset.mem_compl.mp aj) same.symm).symm
    exact unique _ _ (Finset.mem_compl.mp ai) same
  have cap := Finset.card_le_univ ((insert x A).image tag)
  rw [Finset.card_image_iff.mpr inj,Finset.card_insert_of_notMem out] at cap
  have sum := Finset.card_add_card_compl (defects g d E)
  unfold A at cap
  simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at cap sum
  omega

end
end FinalWeave.Angle
#print axioms FinalWeave.Angle.xor_flat
#print axioms FinalWeave.Angle.fork
#print axioms FinalWeave.Angle.many_gaps
