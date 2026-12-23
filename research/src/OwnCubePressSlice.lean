import OwnCubePressPrice

/-! Make the last decision row-dependent. Every row still uses a
public printed request. A Run replays the shared response prefix,
then appends the actual masked final difference to the fast side. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Weave.OddCube (Corner)
open Refund.WeaveBack (Regular)
variable {p : Bits} {n u E : ℕ} (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot E → Input n) (S : Finset (Slot E)) (dir : Bool)

def sectionPlane : Square E := Matrix.of fun i j =>
  plane s P z dir (decide (i∉S)) f i j

def sectionCube (e : Corner ↪ Slot E) : FinalWeave.Kernel.Panel :=
  fun i j => realCube s P z f e dir (decide (e i∉S)) i j

theorem observed (inj : Function.Injective f) (sat : z∈SAT.language) :
    sectionPlane s P z f S dir=mask S := by
  ext i j
  have h : observe s dir (decide (i∉S)) (middle P z) (queryWord P (f i) (f j))=true ↔
      i∈S ∨ i=j := by
    by_cases live : i∈S
    · simp only [live,not_true_eq_false,decide_false]
      exact iff_of_true ((free_bit s P z _ _ dir).mpr (.inr sat)) (.inl trivial)
    simp only [live,not_false_eq_true,decide_true,false_or]
    exact (locked_bit s P z _ _ dir).trans inj.eq_iff
  simp only [sectionPlane,plane,mask,Matrix.of_apply,h]

theorem observed_cube (inj : Function.Injective f) (sat : z∈SAT.language)
    (e : Corner ↪ Slot E) (i j : Corner) :
    sectionCube s P z f S dir e i j=true ↔ i≠j ∨ e i∈S := by
  rw [sectionCube,physical_cube]
  by_cases live : e i∈S
  · simp only [live,not_true_eq_false,decide_false]
    exact iff_of_true ((free P z f e inj i j).mpr (.inr sat)) (.inr trivial)
  simp only [live,not_false_eq_true,decide_true,or_false]
  exact pinned P z f e inj i j

def replay : Run E where
  replay := ⟨1,fun _ => -Refund.answers s P z f 0⟩
  fast := ⟨n+n+1,fun i => if i.val=n+n then
    sectionPlane s P z f S dir-Refund.answers s P z f (n+n)
    else Refund.answers s P z f (i.val+1)-Refund.answers s P z f i.val⟩

theorem run_total :
    (replay s P z f S dir).Zhat-(replay s P z f S dir).F=sectionPlane s P z f S dir := by
  unfold Run.Zhat Run.F PNP.Replay.History.value replay
  dsimp only
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_one,Fin.val_last,ite_eq_left rfl]
  have r (i : Fin (n+n)) : i.val≠n+n := i.isLt.ne
  simp only [Fin.val_castSucc,r,ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun k => Refund.answers s P z f (k+1)-Refund.answers s P z f k)]
  rw [Finset.sum_range_sub];abel

def Price (s : Supply) (r : Run (3*u)) (A : Finset (Slot (3*u))) :=
  let M := 2^(3*u)
  ∃ a d : PNP.ArithmeticTransfer.Joint s u,
    a.run=r ∧ d.run=r ∧ Regular s a ∧
    d.first.G= -broadcast A ∧ d.second.G=broadcast A ∧ d.first.L=0 ∧ d.second.L=0 ∧
    ∀ q, a.precise q ∧ d.precise q ∧
      d.first.price q=q*A.card ∧ d.second.price q=q*Aᶜ.card ∧ d.charge q=q*M ∧
      a.charge q=d.charge q+(if A.Nonempty then q else 0) ∧
      (∀ v : PNP.ArithmeticTransfer.Joint s u, v.run=r → Regular s v → a.charge q≤v.charge q) ∧
      (4*(3*u)≤q → ∀ v : PNP.ArithmeticTransfer.Joint s u, v.precise q → d.charge q≤v.charge q)

theorem section_price (f : Slot (3*u) → Input n) (A : Finset (Slot (3*u)))
    (pos : 0<u) (inj : Function.Injective f) (sat : z∈SAT.language) :
    Price s (replay s P z f A dir) A := by
  have read := (run_total s P z f A dir).trans (observed s P z f A dir inj sat)
  obtain ⟨a,ar,reg,ha⟩ := exact_price s _ A pos read
  obtain ⟨d,dr,l,r,v,w,hd⟩ := recover_mask s _ A read
  refine ⟨a,d,ar,dr,reg,l,r,v,w,fun q => ?_⟩
  obtain ⟨aok,ac,min⟩ := ha q
  obtain ⟨dok,dl,du,dc⟩ := hd q
  refine ⟨aok,dok,dl,du,dc,?_,min,fun bits t ok =>
    dc.trans_le (PNP.ArithmeticTransfer.joint_lower t pos bits ok)⟩
  rw [ac,dc,Nat.mul_add];split <;> simp

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.observed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.observed_cube
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.run_total
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.section_price
