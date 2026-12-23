import OwnCubeOriginPartial

/-! One set of full packets with equal current replies of the
actual global chooser and identical reports of the supplied
3-SAT reader. A single exact completion per packet produces
the original tensor on the entire chosen index set. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Pairs (Input)
open PNP.Replay (Slot Square)
open PNP.Weaving (Supply)
open Bundle (stride)
namespace IndexSAT
variable {p : Bits} {n E K : ℕ} {T : Finset Bits} {F : Bits → Bits} {s : Supply}
    {P : Pairs p n}

structure Cohort (s : Supply) (P : Pairs p n) (F : Bits → Bits) (T : Finset Bits)
    (f : Slot E → Input n) : Prop where
  distinct : Function.Injective f
  one : ∃ c, ∀ i, P.now F (f i)=c ∧ c∈cover p (P.first (f i)).toFinset
  same : ∀ i j, report s P (f i) []=report s P (f j) []
  live : ∀ i, reply s P (f i) []=true
  separate : ∀ i j, i≠j → ∃ r, f i r≠f j r ∧
    Disjoint (cover p (P.full (f i) r T).toFinset) (cover p (P.full (f j) r T).toFinset) ∧
    P.later F T (f i) r ≠ P.later F T (f j) r

def matrix (s : Supply) (P : Pairs p n) (f : Slot E → Input n) : Square E :=
  Matrix.of fun i j => if reply s P (f i) (check (f j)) then 1 else 0

theorem matrix_eq {u : ℕ} {f : Slot (3*u) → Input n} (distinct : Function.Injective f) :
    matrix s P f=PNP.KernelTensor.matrix s.middle u := by
  rw [PNP.KernelTensor.matrix_eq s.legal]
  ext i j
  simp only [matrix,Matrix.of_apply,diagonal,distinct.eq_iff,Matrix.one_apply]

theorem pick_group {X Y : Type} {S : Finset X} {A : Finset Y}
    (w : X → Y) (room : ∀ x∈S, w x∈A)
    (cap : A.card*2^E≤S.card) (start : S.Nonempty) :
    ∃ f : Slot E → X, Function.Injective f ∧ (∀ i, f i∈S) ∧ ∀ i j, w (f i)=w (f j) := by
  let G (y : Y) := S.filter (fun x => w x=y)
  obtain ⟨x,m⟩ := start
  have yes : A.Nonempty := ⟨_,room x m⟩
  obtain ⟨y,_,best⟩ := Finset.exists_max_image A (fun y => (G y).card) yes
  have sub : S ⊆ A.biUnion G := fun x m =>
    Finset.mem_biUnion.mpr ⟨w x,room x m,Finset.mem_filter.mpr ⟨m,rfl⟩⟩
  have total := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum best))
  rw [Finset.sum_const,smul_eq_mul] at total
  have high : Fintype.card (Slot E)≤Fintype.card ↥(G y) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Nat.le_of_mul_le_mul_left (cap.trans total) (Finset.card_pos.mpr yes)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le high
  exact ⟨fun i => (g i).val,fun _ _ eq => g.injective (Subtype.ext eq),
    fun i => (Finset.mem_filter.mp (g i).property).1,fun i j =>
      (Finset.mem_filter.mp (g i).property).2.trans (Finset.mem_filter.mp (g j).property).2.symm⟩

theorem cohort (s : Supply) (core : Core p T) (pick : Feedback.Native.chooses F)
    (P : Pairs p n) (rates : Rates p K n)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (pair u v)∈A)
    (cap : A.toFinset.card+E≤n/2-stride p) :
    ∃ f : Slot E → Input n, Cohort s P F T f := by
  obtain ⟨S,c,sz,uniform,_⟩ := P.fibre core pick rates.fee.le (Nat.div_le_self ..)
  have enough : A.toFinset.card*2^E≤S.card := by
    have l : A.toFinset.card≤2^A.toFinset.card := Nat.lt_two_pow_self.le
    exact (Nat.mul_le_mul_right (2^E) l).trans
      ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right (by decide) cap).trans sz))
  have nonempty : S.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le sz)
  obtain ⟨f,inj,mem,same⟩ := pick_group (fun x => report s P x [])
    (fun _ _ => List.mem_toFinset.mpr (legal _ _)) enough nonempty
  exact ⟨f,inj,⟨c,fun i => uniform.1 _ (mem i)⟩,same,fun _ => old P _ s,
    fun i j ne => uniform.2 _ (mem i) _ (mem j) (fun eq => ne (inj eq))⟩

theorem room_bound {u α : ℕ} (rates : Rates p K n) (pos : 0<K)
    (large : 80*K≤p.length) (letters : α≤u) (depth : u≤p.length) :
    α+3*u≤n/2-stride p := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<20*K by positivity)
  have bound : 20*K*(α+3*u)≤p.length^6 := by
    calc
      _ ≤ 20*K*(4*p.length) := Nat.mul_le_mul_left _ (by omega)
      _ = 80*K*p.length := by ring
      _ ≤ p.length*p.length := Nat.mul_le_mul_right _ large
      _ = p.length^2 := by ring
      _ ≤ p.length^6 := Nat.pow_le_pow_right (by omega) (by decide)
  exact bound.trans rates.states

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.matrix_eq
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.cohort
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.room_bound
