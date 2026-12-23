import OwnCubeRefundBlock

/-! The same group has equal short prefix codes, equal initial
finite signatures on BOTH boards, and a small separating block of
original 3-SAT probes. The choice of block is mathematical. No
uniform procedure for finding that block is assumed. -/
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

open Bundle (stride)
open Feedback.Native (chooses)
open FinalWeave.Cube (Core)

variable {p : Bits} {n E K α : ℕ} {P : Pairs p n}
    {F : Bits → Bits} {T : Finset Bits} {s : Supply}

def view (s : Supply) (P : Pairs p n) (z : Bits) (x : Input n) :=
  PNP.TriangleSimulation.signature s.reader.level (pair (Switch.encode P z) (tape P x))

structure Selected (s : Supply) (P : Pairs p n) (F : Bits → Bits) (T : Finset Bits)
    (z : Bits) (f : Slot E → Input n) (b : Fin (4*E) → Fin n) : Prop where
  matching : Cohort s P F T f
  guard : ∀ i j, view s P z (f i)=view s P z (f j)
  reads : Function.Injective (fun i k => IndexSAT.reply s P (f i) (probe (b k)))

theorem capacity {u : ℕ} (rates : Rates p K n) (pos : 0<K)
    (large : 400*K≤p.length) (letters : α≤u) (depth : u≤p.length) :
    2*α+Block.depth n (3*u)≤n/2-stride p := by
  have power : p.length≤p.length^3 := Nat.le_self_pow (by decide) _
  have enough : 20*p.length^3≤n/2-stride p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<20*K by positivity)
    calc
      _ = 400*K*p.length^3 := by ring
      _ ≤ p.length^3*p.length^3 := Nat.mul_le_mul_right _ (by omega)
      _ = p.length^6 := by ring
      _ ≤ _ := rates.states
  unfold Block.depth
  unfold stride at *
  omega

theorem extract (core : Core p T) (pick : chooses F) (P : Pairs p n)
    (rates : Rates p K n) (z : Bits) (pos : 0<E)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (pair u v)∈A)
    (cap : 2*A.toFinset.card+Block.depth n E≤n/2-stride p) :
    ∃ (f : Slot E → Input n) (b : Fin (4*E) → Fin n), Selected s P F T z f b := by
  obtain ⟨S,c,size,ok,_⟩ := P.fibre core pick rates.fee.le (Nat.div_le_self ..)
  let alphabet := A.toFinset ×ˢ A.toFinset
  let see (x) := (IndexSAT.report s P x [],view s P z x)
  have lim (x) (_ : x∈S) : see x∈alphabet := Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr (legal _ _),List.mem_toFinset.mpr (legal _ _)⟩
  have enough : alphabet.card*2^(Block.depth n E)≤S.card := by
    have a : A.toFinset.card≤2^A.toFinset.card := Nat.lt_two_pow_self.le
    have bound : alphabet.card ≤ 2^(2*A.toFinset.card) := by
      rw [show alphabet=A.toFinset ×ˢ A.toFinset from rfl,Finset.card_product,two_mul,pow_add]
      exact Nat.mul_le_mul a a
    exact (Nat.mul_le_mul_right _ bound).trans
      ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right (by decide) cap).trans size))
  have nonempty : S.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le size)
  obtain ⟨g,one,mem,eq⟩ := pick_group see lim enough nonempty
  have good : 0<n := (by decide : 0<2).trans_le rates.many
  obtain ⟨j,e,small⟩ := Block.find good (by omega : 0<4*E) g one (Block.enough n E)
  have inj : Function.Injective e := fun i h equal => small (congrArg (Block.restrict good g j) equal)
  refine ⟨g ∘ e,Block.site good j,
    ⟨⟨one.comp inj,⟨c,fun _ => (ok.1 _ (mem _))⟩,
      fun i l => congrArg Prod.fst (eq (e i) (e l)),fun _ => IndexSAT.old _ _ _,
      fun i l ne => ok.2 _ (mem _) _ (mem _) (fun a => ne ((one.comp inj) a))⟩,
      fun i l => congrArg Prod.snd (eq (e i) (e l)),?_⟩⟩
  simp only [IndexSAT.one,Function.comp_apply]
  exact small

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.capacity
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.extract
