import OwnCubePressOrderRows

/-! Obtain the row label from its live extensions on the locked
public board. The full signed request is the greatest permitted
word of that length, even among completely unstructured requests. -/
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

variable {p z : Bits} {n : ℕ} (s : Supply) (P : Pairs p n) (x : Input n) (dir : Bool)

theorem bitwise {a b : Bits} (size : a.length=b.length)
    (incl : ∀ k<a.length, Assignment.get a k=true → Assignment.get b k=true) :
    Nat.fromBits a≤Nat.fromBits b := by
  induction a generalizing b with
  | nil => simp [Nat.fromBits]
  | cons v a ih =>
    cases b with
    | nil => simp at size
    | cons w b =>
      have same := Nat.succ.inj size
      have start : v=true → w=true := incl 0 (Nat.succ_pos _)
      have tail := ih (b:=b) same (fun k h => incl (k+1) (Nat.succ_lt_succ h))
      rw [Nat.fromBits,Nat.fromBits,same]
      cases v <;> cases w <;> simp_all
      exact tail.trans (Nat.le_add_left ..)

theorem largest {u : Bits} (size : u.length=n+n) (ok : Valid x u) :
    Nat.fromBits u≤stamp x := by
  apply bitwise (size.trans (len x).symm)
  intro k h yes
  rw [size] at h
  by_cases left : k<n
  · let i : Fin n := ⟨k,left⟩
    have e := at_left x (fun j => !(x j)) i []
    rw [List.append_nil] at e
    exact e.trans (ok.1 i yes)
  let i : Fin n := ⟨k-n,by omega⟩
  have pos : k=n+i.val := (Nat.add_sub_of_le (by omega)).symm
  rw [pos] at yes ⊢
  have e := at_right x (fun j => !(x j)) i []
  rw [List.append_nil] at e
  exact e.trans (by rw [ok.2 i yes];rfl)

theorem locked_valid {u : Bits} (size : u.length=n+n)
    (ok : observe s dir true (middle P z) (tape P x++u)=true) : Valid x u := by
  let φ := Switch.target z
  have wide : (tape P x++u).length=Switch.key p n := by
    rw [List.length_append,IndexSAT.size,size,Switch.key]
  rw [public_iff,middle,Switch.printed,held dir true (Switch.legal P φ)
    (wide.trans_le (Switch.enough P φ))] at ok
  change Live (Switch.board P φ).encode ((tape P x++u)++[false]) at ok
  obtain ⟨w,⟨⟨ψ,e,_,sat⟩,_⟩,rest,all⟩ := ok
  have eq := CNF.encode_injective e
  subst ψ
  subst w
  let tail := [false]++rest
  rw [List.append_assoc _ [false] rest,List.append_assoc,Switch.holds] at sat
  have off : Assignment.get (tape P x++(u++tail)) (Switch.key p n)=false := by
    rw [←List.append_assoc,←Switch.at_cut,List.drop_left' wide]
    rfl
  have old := sat.1.resolve_right (by rw [off];decide)
  have test := (valid_eval P x (u++tail)).mpr old
  rw [←List.append_assoc] at test
  exact (valid_eval P x u).mp (hereditary P ⟨tail,rfl⟩ test)

theorem maximum (z : Bits) :
    IsGreatest {k : ℕ | ∃ u : Bits, u.length=n+n ∧
      observe s dir true (middle P z) (tape P x++u)=true ∧ Nat.fromBits u=k} (stamp x) := by
  refine ⟨⟨check x,len x,(locked_bit s P z x x dir).mpr rfl,rfl⟩,?_⟩
  rintro _ ⟨u,size,pass,rfl⟩
  exact largest x size (locked_valid s P x dir size pass)

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.bitwise
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.largest
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.locked_valid
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.maximum
