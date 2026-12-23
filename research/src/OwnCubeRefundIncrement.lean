import OwnCubeRefundSameBoard

/-! After the first square, all further changes have a single
common row. On the SAT-positive branch the change is nonzero,
hence has rank exactly one. The refreshed matrix still carries
every row difference of I. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {E n q : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot E → Input n)

def value (q : ℕ) := pulse (driver s P z f) (q-1)

theorem next (q : ℕ) (pos : 1≤q) :
    value s P z f (q+1)=value s P z f q * value s P z f q := by
  unfold value
  rw [show q+1-1=(q-1)+1 by omega,pulse]

theorem shape (inj : Function.Injective f) (wide : 2≤E) (bits : 2≤q) :
    ∃ b : ℤ, value s P z f q=base E b := by
  by_cases sat : z∈Complexity.SAT.language
  · obtain ⟨b,eq⟩ := strong s P z f inj sat wide bits
    exact ⟨_,eq⟩
  exact ⟨0,by simp [value,power,start_negative s P z f inj sat,base]⟩

theorem gaps (inj : Function.Injective f) (wide : 2≤E) (bits : 2≤q)
    (i j k : Slot E) :
    value s P z f q i k-value s P z f q j k=
      (1 : Square E) i k-(1 : Square E) j k := by
  obtain ⟨b,e⟩ := shape s P z f inj wide bits
  rw [e,base]
  simp [allOn]

theorem rank_one {Y : Square E} {b : ℤ} (eq : ∀ i j, Y i j=(b:ℝ)) (nonzero : b≠0) :
    Y.rank=1 := by
  let U : _root_.Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let V : _root_.Matrix (Fin 1) (Slot E) ℝ := Matrix.of fun _ _ => (b:ℝ)
  have prod : U*V=Y := by ext i j; simp [Matrix.mul_apply,U,V,eq]
  let pick : Fin 1 → Slot E := fun _ => root E
  have det : (Y.submatrix pick pick).det≠0 := by
    rw [Matrix.det_fin_one,Matrix.submatrix_apply,eq]
    exact_mod_cast nonzero
  have low := Matrix.rank_submatrix_le Y pick pick
  rw [Matrix.rank_of_det_ne_zero det,Fintype.card_fin] at low
  refine le_antisymm ?_ low
  rw [←prod]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

def delta (q : ℕ) := value s P z f (q+1)-value s P z f q

private theorem constant_label {Y : Type} [Subsingleton Y] (y : Y) :
    Port.labels (E:=E) (fun _ => y)=1 := by
  unfold Port.labels
  refine Finset.card_eq_one.mpr ⟨y,?_⟩
  ext a
  exact iff_of_true (Finset.mem_image.mpr ⟨root E,Finset.mem_univ _,Subsingleton.elim ..⟩)
    (Finset.mem_singleton.mpr (Subsingleton.elim ..))

theorem one_row (inj : Function.Injective f) (wide : 2≤E) (bits : 2≤q) :
    ∃ b : ℤ, (∀ i j, delta s P z f q i j=(b:ℝ)) ∧
      (b≠0 ↔ z∈Complexity.SAT.language) ∧
      ∃ d : Bill (E:=E) (delta s P z f q), d.G=0 ∧ d.L=0 ∧ ∀ t, d.price t=t := by
  obtain ⟨a,A⟩ := shape s P z f inj wide bits
  obtain ⟨c,C⟩ := shape s P z f inj wide (by omega : 2≤q+1)
  have eq (i j) : delta s P z f q i j=((c-a : ℤ) : ℝ) := by
    rw [delta,C,A,base,base]
    simp [allOn]
  have nonzero : c-a≠0 ↔ z∈Complexity.SAT.language := by
    constructor
    · intro diff
      by_contra no
      have zero := eq (root E) (root E)
      simp [delta,value,power,start_negative s P z f inj no] at zero
      apply diff
      exact_mod_cast zero.symm
    intro sat e
    have same : value s P z f (q+1)=value s P z f q := by rw [C,A,sub_eq_zero.mp e]
    have now := (deliver s P z f inj wide bits).2.2.1
    have more : Divisible (q+1) (1-value s P z f (q+1)) :=
      (deliver s P z f inj wide (by omega : 2≤q+1)).2.1
    rw [same] at more
    exact now.mp more sat
  obtain ⟨d,g,l,price⟩ := Port.rows_bill (E:=E) (fun _ => ()) (fun _ _ => c-a) eq
  have one : Port.labels (E:=E) (fun _ => ())=1 := by
    exact constant_label ()
  exact ⟨c-a,eq,nonzero,d,g,l,fun t => (price t).trans (by rw [one,Nat.mul_one])⟩

theorem increment (inj : Function.Injective f) (wide : 2≤E) (bits : 2≤q) :
    (value s P z f q).rank=2^E ∧ (value s P z f (q+1)).rank=2^E ∧
      (delta s P z f q).rank=(if z∈Complexity.SAT.language then 1 else 0) := by
  obtain ⟨b,eq,nonzero,_⟩ := one_row s P z f inj wide bits
  refine ⟨(deliver s P z f inj wide bits).2.2.2.1,
    (deliver s P z f inj wide (by omega : 2≤q+1)).2.2.2.1,?_⟩
  split
  · next sat => exact rank_one eq (nonzero.mpr sat)
  next no =>
    have off : b=0 := Classical.byContradiction fun e => no (nonzero.mp e)
    have zero : delta s P z f q=0 := by ext i j;rw [eq,off];simp
    rw [zero,Matrix.rank_zero]

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.next
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.gaps
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.one_row
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.increment
