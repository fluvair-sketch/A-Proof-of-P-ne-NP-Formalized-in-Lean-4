import OwnPortBoard
import OwnPortRows

/-! A row of the predicted matrix can depart from the common
response only after its distinguishing input bit has been visited.
The ordered list uses the actual baseline probe order, retaining
repeated reads as zero increments. Values are measured at one fixed
deadline t. No running time is inferred from this matrix expansion. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.CircuitCode
open PNP.Replay
open Needle (Bits Probe)
open scoped Classical
noncomputable section

variable {E : ℕ} {σ : Type} (b : Board E) (P : Probe σ Bits) (t : ℕ)

def answer (i : Slot E) := P.answer (b.codes i).encode t
def visited := Finset.univ.filter (fun i => b.site i∈P.used b.base t)
def misses := Finset.univ.filter (fun i => b.answer P t i≠some (b.row i))
def mark (y : Option Bits) (j : Slot E) : ℤ := if y=some (b.row j) then 1 else 0

def prediction : Square E :=
  Matrix.of fun i j => (b.mark (b.answer P t i) j : ℝ)

def common : Square E :=
  Matrix.of fun _ j => (b.mark (P.answer b.base t) j : ℝ)

theorem unseen (i : Slot E) (h : b.site i∉P.used b.base t) :
    b.answer P t i=P.answer b.base t := by
  apply congrArg P.out
  apply P.agree
  intro k used
  exact (b.single i).2.2.2 k (fun eq => h (eq ▸ used))

theorem visited_card : (b.visited P t).card≤t := by
  have sub : (b.visited P t).image b.site⊆P.used b.base t := by
    intro k m
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact (Finset.mem_filter.mp h).2
  have e := (Finset.card_le_card sub).trans (P.size b.base t)
  rwa [Finset.card_image_of_injective _ b.sites] at e

theorem image : labels (b.answer P t)≤(b.visited P t).card+1 := by
  let f := b.answer P t
  let T := b.visited P t
  have sub : Finset.univ.image f⊆insert (P.answer b.base t) (T.image f) := by
    intro u m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    by_cases h : b.site i∈P.used b.base t
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
    exact Finset.mem_insert.mpr (.inl (b.unseen P t i h))
  have count : labels (b.answer P t)=(Finset.univ.image f).card := by
    unfold labels
    congr 1
    ext y
    simp [f]
  rw [count]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ Finset.card_image_le))

def partialRead (k : ℕ) : Square E := Matrix.of fun i j =>
  if b.site i∈P.used b.base k then b.prediction P t i j else b.common P t i j

theorem start : b.partialRead P t 0=b.common P t := by
  ext i j
  simp [partialRead,Needle.Probe.used]

theorem finish : b.partialRead P t t=b.prediction P t := by
  ext i j
  simp only [partialRead,Matrix.of_apply]
  split
  · rfl
  rename_i h
  simp only [prediction,common,Matrix.of_apply,b.unseen P t i h]

def step (k : ℕ) := b.partialRead P t (k+1) - b.partialRead P t k

theorem off_step (k : ℕ) (i : Slot E)
    (other : b.site i≠P.ask (P.state b.base k)) (j : Slot E) : b.step P t k i j=0 := by
  have hold : b.site i∈P.used b.base (k+1) ↔ b.site i∈P.used b.base k := by
    rw [Needle.Probe.used]
    split <;> simp [other]
  simp only [step,Matrix.sub_apply,partialRead,Matrix.of_apply,hold,sub_self]

theorem one_step (k : ℕ) {i j a d : Slot E}
    (x : b.step P t k i a≠0) (y : b.step P t k j d≠0) : i=j := by
  have first : b.site i=P.ask (P.state b.base k) := by
    by_contra ne
    exact x (b.off_step P t k i ne a)
  have last : b.site j=P.ask (P.state b.base k) := by
    by_contra ne
    exact y (b.off_step P t k j ne d)
  exact b.sites (first.trans last.symm)

def replay : Run E where
  replay := ⟨1,fun _ => -b.common P t⟩
  fast := ⟨t,fun k => b.step P t k.val⟩

theorem sum_steps : (b.replay P t).Zhat=b.prediction P t-b.common P t := by
  change (∑ i : Fin t, b.step P t i.val) = _
  rw [Fin.sum_univ_eq_sum_range (b.step P t)]
  unfold step
  rw [Finset.sum_range_sub,b.finish,b.start]

theorem shared : (b.replay P t).Zhat-(b.replay P t).F=b.prediction P t := by
  rw [sum_steps]
  change b.prediction P t-b.common P t-(∑ _ : Fin 1, -b.common P t)=_
  rw [Fin.sum_univ_one]
  abel

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.image
#print axioms CoastlineQ.Own.Port.Board.one_step
#print axioms CoastlineQ.Own.Port.Board.shared
