import OwnCubeRefundUpgrade

/-! Pool all changes, even across an arbitrarily long run.
There is still only one net rank-one increment on the positive
branch. Compare its separate price with the two complete, valid
bills evaluated at one and the same final precision. -/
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

variable {p : Bits} {n E u q r : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits)

section
variable (f : Slot E → Input n)

def gain (q r : ℕ) := value s P z f r-value s P z f q

theorem merge_updates (q d : ℕ) :
    (∑ i ∈ Finset.range d, delta s P z f (q+i))=gain s P z f q (q+d) := by
  let Y (i) := value s P z f (q+i)
  change (∑ i ∈ Finset.range d, (Y (i+1)-Y i))=Y d-Y 0
  exact Finset.sum_range_sub Y d

theorem single (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) (wide : 2≤E)
    (bits : 2≤q) (higher : q<r) :
    (gain s P z f q r).rank=1 ∧
      ∃ b : Bill (E:=E) (gain s P z f q r), b.G=0 ∧ b.L=0 ∧ ∀ d, b.price d=d := by
  obtain ⟨a,A⟩ := shape s P z f inj wide bits
  obtain ⟨c,C⟩ := shape s P z f inj wide (bits.trans higher.le)
  have eq (i j) : gain s P z f q r i j=((c-a : ℤ) : ℝ) := by
    rw [gain,C,A,base,base]
    simp [allOn]
  have ne : c-a≠0 := by
    intro zero
    have same : value s P z f r=value s P z f q := by rw [C,A,sub_eq_zero.mp zero]
    have more : Divisible r (1-value s P z f r) :=
      (deliver s P z f inj wide (bits.trans higher.le)).2.1
    rw [same] at more
    exact (deliver s P z f inj wide bits).2.2.1.mp (reduce_power more higher) sat
  let pay : Piece E :=
    { width := 1
      height := 0
      left := Matrix.of fun _ _ => 1
      right := Matrix.of fun _ _ => ((c-a : ℤ) : ℝ)
      clears := fun _ _ => ⟨c-a,by simp [Matrix.mul_apply]⟩ }
  have represented : pay.matrix=gain s P z f q r := by
    ext i j
    simp only [Piece.matrix,pay,Matrix.mul_apply,Matrix.of_apply,Fin.sum_univ_one,one_mul,eq]
  let book : Bill (E:=E) (gain s P z f q r) :=
    ⟨1,fun _ => pay,0,0,by rw [Fin.sum_univ_one,represented,add_zero,add_zero]⟩
  exact ⟨rank_one eq ne,book,rfl,rfl,fun d => by simp [book,Bill.price,pay]⟩
end

def Settlement (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)
    (q r : ℕ) :=
  let M := 2^(3*u)
  ∃ old new : PNP.ArithmeticTransfer.Joint s u, ∃ ticket : Bill (E:=3*u) (gain s P z f q r),
    Settled s P z f q old ∧ Settled s P z f r new ∧ old.run=new.run ∧
    (¬old.precise r) ∧ new.precise r ∧
    (gain s P z f q r).rank=1 ∧ ticket.G=0 ∧ ticket.L=0 ∧
    material new.second=material old.second+material ticket ∧
    ticket.price r=r ∧ old.charge q+ticket.price r<r*M ∧
    old.charge r=new.charge r ∧ new.charge r = old.charge q+(r-q)*M ∧
    (∀ v : PNP.ArithmeticTransfer.Joint s u, v.run = old.run → v.precise r →
      old.charge q+(r-q)*M≤v.charge r) ∧
    ∀ net : Network new, old.charge q+(r-q)*M≤rankCost net.parts r

theorem apparent {M : ℕ} (margin : q+1<M) (higher : q<r) : q*M+r<r*M := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le higher
  change r=q+1+k at e
  rw [e,Nat.add_mul (q+1) k M,Nat.succ_mul q M]
  have room := Nat.le_mul_of_pos_right k (show 0<M by omega)
  omega

theorem rounds (f : Slot (3*u) → Input n) (inj : Function.Injective f)
    (sat : z∈Complexity.SAT.language) (pos : 0<u)
    (bits : 4*(3*u)≤q) (margin : q+1<2^(3*u)) (higher : q<r) :
    Settlement s P z f q r := by
  obtain ⟨old,a,rates⟩ := charged s P z f inj pos bits
  obtain ⟨new,b,_⟩ := charged s P z f inj pos (bits.trans higher.le)
  obtain ⟨dim,d,g,l,price⟩ := single s P z f inj sat (by omega) (by omega : 2≤q) higher
  have exact : material d=gain s P z f q r := by
    have eq := d.identity
    rw [g,l,add_zero,add_zero] at eq
    exact eq.symm
  have bad : ¬old.precise r := by
    intro ok
    have many := ok.1
    rw [a.error] at many
    exact (deliver s P z f inj (by omega) (by omega : 2≤q)).2.2.1.mp
      (reduce_power many higher) sat
  have add : old.charge q+(r-q)*2^(3*u)=r*2^(3*u) := by
    rw [a.total,←Nat.add_mul,Nat.add_sub_of_le higher.le]
  refine ⟨old,new,d,a,b,a.timeline.trans b.timeline.symm,bad,b.now,dim,g,l,?_,price _,
    ?_,(rates _).trans b.total.symm,b.total.trans add.symm,?_,?_⟩
  · rw [a.second,b.second,exact,gain];abel
  · rw [price,a.total];exact apparent margin higher
  · intro v _ ok
    rw [add]
    exact PNP.ArithmeticTransfer.joint_lower v pos (bits.trans higher.le) ok
  intro net
  rw [add]
  exact b.lower net

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.merge_updates
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.single
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.apparent
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.rounds
