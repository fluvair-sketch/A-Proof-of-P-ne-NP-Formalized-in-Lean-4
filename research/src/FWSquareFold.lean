import FWSquareLayer

/-! Number the events of the given record in opening order, starting
    from zero. Rank t contributes 2t+1 ordered cells. A mirrored band
    contains exactly 2*M*width cells, independent of the band number. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

abbrev Idx (E : ℕ) := Fin ((2^E)^2)
def depth (i : Slot E) := (Press.opened r (r.clock i+2)).card
def born (x : Idx E) := depth r (entry r (index E x))

theorem event_count (i : Slot E) :
    (Press.opened r (r.clock i+1)).card=depth r i+1 := by
  obtain ⟨eq,off⟩ := Press.one_step r i
  rw [eq,Finset.card_insert_of_notMem off]
  rfl

theorem depth_lt (i : Slot E) : depth r i < 2^E := by
  have a := Finset.card_le_univ (Press.opened r (r.clock i+1))
  rw [event_count,Fintype.card_fin] at a
  exact a

theorem same_event (wide : 0<E) (x y : Idx E) :
    at_event r x=at_event r y ↔ born r x=born r y := by
  unfold at_event born
  rw [total_iff wide,event_count,event_count,Nat.add_right_cancel_iff]

theorem depth_onto (wide : 0<E) (t : ℕ) (lt : t<2^E) :
    ∃ i, depth r i=t := by
  let order : Slot E → Slot E := fun i => ⟨depth r i,depth_lt r i⟩
  have inj : Function.Injective order := by
    intro i j same
    have eq : depth r i=depth r j := congrArg Fin.val same
    apply distinguishes r wide
    rw [total_iff wide,event_count,event_count,eq]
  obtain ⟨i,h⟩ := (Finite.injective_iff_surjective.mp inj) ⟨t,lt⟩
  exact ⟨i,congrArg Fin.val h⟩

theorem at_depth (wide : 0<E) (t : ℕ) (lt : t<2^E) :
    (fibre (born r) t).card=2*t+1 := by
  obtain ⟨i,hi⟩ := depth_onto r wide t lt
  have eq : fibre (born r) t =
      fibre (at_event r) (total (Press.opened r (r.clock i+1))) := by
    ext x
    rw [SquareInfo.inside,SquareInfo.inside,at_event,total_iff wide,event_count,event_count,hi]
    exact (Nat.add_right_cancel_iff).symm
  rw [eq,count_seen r wide,layer_count]
  exact congrArg (fun x => 2*x+1) hi

def before (t : ℕ) := Finset.univ.filter (fun x : Idx E => born r x<t)
def band (a b : ℕ) := before r b \ before r a

theorem in_band (a b : ℕ) (x : Idx E) :
    x∈band r a b ↔ a≤born r x ∧ born r x<b := by
  simp only [band,before,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,
    not_lt,and_comm]

theorem add_band {a b : ℕ} (le : a≤b) :
    (band r a b).card+(before r a).card=(before r b).card := by
  have sub : before r a ⊆ before r b := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.trans_le le⟩
  exact Finset.card_sdiff_add_card_eq_card sub

theorem square_prefix (wide : 0<E) (t : ℕ) (le : t≤2^E) :
    (before r t).card=t^2 := by
  induction t with
  | zero => simp [before]
  | succ t ih =>
    have right : band r t (t+1)=fibre (born r) t := by
      ext x
      rw [in_band,SquareInfo.inside]
      omega
    have eq := add_band r (Nat.le_succ t)
    rw [right,at_depth r wide t le,ih (by omega)] at eq
    nlinarith

theorem band_size (wide : 0<E) {a b : ℕ} (lo : a≤b) (hi : b≤2^E) :
    (band r a b).card + a^2 = b^2 := by
  have h := add_band r lo
  rwa [square_prefix r wide a (lo.trans hi),square_prefix r wide b hi] at h

/-- This observation is computable from the event credit alone on the
    fixed record. The extra assumption is which event belongs to the cell. -/
def foldAt (w : ℕ) (x : Idx E) := min (born r x) (2^E-1-born r x) / w

theorem from_total (wide : 0<E) (w : ℕ) :
    ∃ read : ℝ → ℕ, ∀ x, read (at_event r x)=foldAt r w x := by
  let read := fun y => if h : ∃ x, at_event r x=y then foldAt r w h.choose else 0
  refine ⟨read,fun x => ?_⟩
  have mem : ∃ z, at_event r z=at_event r x := ⟨x,rfl⟩
  unfold read
  rw [dif_pos mem]
  unfold foldAt
  rw [(same_event r wide _ _).mp mem.choose_spec]

theorem folded_size (wide : 0<E) {a b : ℕ} (lo : a≤b) (small : 2*b≤2^E) :
    (band r a b ∪ band r (2^E-b) (2^E-a)).card=2*(2^E)*(b-a) := by
  have apart : Disjoint (band r a b) (band r (2^E-b) (2^E-a)) := by
    apply Finset.disjoint_left.mpr
    intro x left right
    rw [in_band] at left right
    omega
  rw [Finset.card_union_of_disjoint apart]
  have first := band_size r wide lo (by omega)
  have last := band_size r wide (a:=2^E-b) (b:=2^E-a) (by omega) (by omega)
  have va : 2^E-a+a=2^E := by omega
  have vb : 2^E-b+b=2^E := by omega
  have delta : b-a+a=b := by omega
  zify at first last va vb delta ⊢
  rw [show ((2^E-b:ℕ):ℤ) = (2:ℤ)^E - b by omega,
      show ((2^E-a:ℕ):ℤ) = (2:ℤ)^E - a by omega] at last
  rw [show ((b-a:ℕ):ℤ) = (b:ℤ) - a by omega]
  linarith

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.at_depth
#print axioms FinalWeave.SquareMask.square_prefix
#print axioms FinalWeave.SquareMask.from_total
#print axioms FinalWeave.SquareMask.folded_size
