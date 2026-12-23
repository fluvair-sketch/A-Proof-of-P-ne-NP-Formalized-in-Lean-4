import FWSquareOpposite

/-! Fold the opposite-read trace classes. Class zero consists of the
    entire diagonal. Pair it with the midpoint, and pair k with M-k.
    This does not require the diagonal cells to expose a clock. -/
namespace FinalWeave.SquareMask
open Complexity CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process)
open PNP.Replay (Slot)
open SquareInfo (fibre Recover)
open scoped Classical
noncomputable section
variable {E j l a b w K : ℕ} {m : Cube.Machines} {q : Process m}
    {A : TM j} {B : Port.Board E} (r : Record q A l B)

def twin (x : Idx E) :=
  if tone r x=0 then 2^E/2 else min (tone r x) (2^E-tone r x)

def grouped (w : ℕ) (x : Idx E) := (twin r x-1)/w

theorem from_trace (w : ℕ) :
    ∃ read : (ℕ → Prop) → ℕ, ∀ x, read (trace r x)=grouped r w x := by
  let read := fun y => if h : ∃ x, trace r x=y then grouped r w h.choose else 0
  refine ⟨read,fun x => ?_⟩
  have ex : ∃ z, trace r z=trace r x := ⟨x,rfl⟩
  unfold read
  rw [dite_eq_left ex]
  unfold grouped twin
  rw [determined r ex.choose_spec]

theorem even_width (wide : 0<E) : 2*(2^E/2)=2^E := by
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero wide.ne'
  rw [h,pow_succ]
  omega

theorem tone_lt (x : Idx E) : tone r x<2^E := by
  unfold tone
  split
  · exact Nat.two_pow_pos _
  exact born_lt r x

theorem twin_range (wide : 0<E) (x : Idx E) :
    0<twin r x ∧ twin r x≤2^E/2 := by
  have lt := tone_lt r x
  have even := even_width wide
  unfold twin
  split <;> omega

theorem twin_count (wide : 0<E) {g : ℕ} (pos : 0<g) (endAt : g≤2^E/2) :
    (fibre (twin r) g).card=2*2^E := by
  let L := if g=2^E/2 then 0 else g
  have even := even_width wide
  have neq : L≠2^E-g := by unfold L; split <;> omega
  have eq : fibre (twin r) g=fibre (tone r) L ∪ fibre (tone r) (2^E-g) := by
    ext x
    rw [SquareInfo.inside,Finset.mem_union,SquareInfo.inside,SquareInfo.inside]
    have lt := tone_lt r x
    unfold L twin
    split_ifs <;> omega
  have sep : Disjoint (fibre (tone r) L) (fibre (tone r) (2^E-g)) :=
    Finset.disjoint_left.mpr fun x h k =>
      neq (((SquareInfo.inside ..).mp h).symm.trans ((SquareInfo.inside ..).mp k))
  rw [eq,Finset.card_union_of_disjoint sep,
    tone_count r wide (by omega : 0<2^E-g) (by omega)]
  unfold L
  split
  · rw [zero_count r wide];omega
  rw [tone_count r wide pos (by omega)];omega

def slice (g w : ℕ) := Finset.univ.filter
  (fun x : Idx E => g<twin r x ∧ twin r x≤g+w)

theorem slice_count (wide : 0<E) (g w : ℕ) (last : g+w≤2^E/2) :
    (slice r g w).card=2*(2^E)*w := by
  induction w with
  | zero =>
    have off : slice r g 0=∅ := by
      ext x
      simp only [slice,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
        iff_false]
      omega
    rw [off,Finset.card_empty,mul_zero]
  | succ w ih =>
    have eq : slice r g (w+1)=slice r g w ∪ fibre (twin r) (g+w+1) := by
      ext x
      simp only [slice,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
        SquareInfo.inside]
      omega
    have sep : Disjoint (slice r g w) (fibre (twin r) (g+w+1)) := by
      apply Finset.disjoint_left.mpr
      intro x m k
      have hi := (Finset.mem_filter.mp m).2.2
      rw [(SquareInfo.inside ..).mp k] at hi
      omega
    rw [eq,Finset.card_union_of_disjoint sep,ih (by omega),
      twin_count r wide (Nat.succ_pos _) (by omega),Nat.mul_succ]

theorem joint_count (wide : 0<E) (pos : 0<w) (dim : 2^E=2*K*w) (g : ℕ) (lt : g<K) :
    (fibre (grouped r w) g).card=2*(2^E)*w := by
  have top : (g+1)*w≤K*w := Nat.mul_le_mul_right _ lt
  have half : 2^E=2*(K*w) := dim.trans (Nat.mul_assoc ..)
  have eq : fibre (grouped r w) g=slice r (g*w) w := by
    ext x
    have first := (twin_range r wide x).1
    have criterion (v : ℕ) : v/w=g ↔ g*w≤v ∧ v<(g+1)*w := by
      rw [←Nat.le_div_iff_mul_le pos,←Nat.div_lt_iff_lt_mul pos]
      omega
    simp only [SquareInfo.inside,grouped,criterion,slice,Finset.mem_filter,Finset.mem_univ,
      true_and,Nat.succ_mul g w]
    omega
  rw [eq]
  apply slice_count r wide
  rw [Nat.succ_mul] at top
  omega

theorem opposite_price (few : a<E) :
    let w := 2^(E-(a+1))
    (∃ read : (ℕ → Prop) → ℕ, ∀ x, read (trace r x)=grouped r w x) ∧
    (∀ x, grouped r w x<2^a) ∧
    (∀ g<2^a, (fibre (grouped r w) g).card=2^(2*E-a)) ∧
    ∀ b, Recover (grouped r w) b ↔ 2*E-a≤b := by
  intro w
  have wide : 0<E := by omega
  have pos : 0<w := Nat.two_pow_pos _
  have dim : 2^E=2*2^a*w := by
    unfold w
    rw [Nat.mul_comm 2 (2^a),←pow_succ,←pow_add,show a+1+(E-(a+1))=E by omega]
  have bits : 2*(2^E)*w=2^(2*E-a) := by
    unfold w
    rw [Nat.mul_comm 2 (2^E),←pow_succ,←pow_add,show E+1+(E-(a+1))=2*E-a by omega]
  have bound (x) : grouped r w x<2^a := by
    have endAt := (twin_range r wide x).2
    have half : 2^E=2*(2^a*w) := dim.trans (Nat.mul_assoc ..)
    rw [grouped,Nat.div_lt_iff_lt_mul pos]
    have nt := Nat.two_pow_pos E
    omega
  have num (g : ℕ) (lt : g<2^a) : (fibre (grouped r w) g).card=2^(2*E-a) :=
    (joint_count r wide pos dim g lt).trans bits
  refine ⟨from_trace r w,bound,num,fun b => ?_⟩
  rw [SquareInfo.exact (by positivity)]
  constructor
  · intro law
    have h := law 0
    rw [num 0 (Nat.two_pow_pos _)] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  intro le g
  by_cases small : g<2^a
  · rw [num _ small]
    exact Nat.pow_le_pow_right (by decide) le
  have empty : fibre (grouped r w) g=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hit
    exact small (((SquareInfo.inside ..).mp hit) ▸ bound x)
  simp [empty]

end
end FinalWeave.SquareMask
#print axioms FinalWeave.SquareMask.from_trace
#print axioms FinalWeave.SquareMask.twin_count
#print axioms FinalWeave.SquareMask.joint_count
#print axioms FinalWeave.SquareMask.opposite_price
