import OwnCubeInterval
import OwnCubePair
import CubeHeadAgreement

/-! The initial work and output heads both sit on the blank
following the short payload. The spelling of this special INIT and
its truth value for *every byte string* are independent of the free
payload bits, at fixed machine and page length. -/
namespace CoastlineQ.Own.Cube.Migrate
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Saturation hiding W
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ} {r s c : W}

theorem heads (same : Same A i j) :
    Head.startPair (Select.packet A i)=Head.startPair (Select.packet A j) :=
  congrArg (fun m : Meta (machine A).toTM.Q => Slice.heads m) (sameMeta A same)

theorem names (same : Same A i j) : Head.home A i r ↔ Head.home A j r := by
  change decode A i r=some (.initial (Head.startPair (Select.packet A i))) ↔
    decode A j r=some (.initial (Head.startPair (Select.packet A j)))
  have w : decode A i r=decode A j r := by unfold decode;rw [(fields A same).1]
  rw [w,heads A same]

theorem blank (same : Same A i j) :
    ¬touches A i j (Head.startPair (Select.packet A i)) := by
  rintro ⟨t,u,e,diff⟩
  have indexEq : u=(Shore.total A i).length := by
    fin_cases t
    · change some (Shore.total A i).length=some u at e
      exact (Option.some.inj e).symm
    change index A (.out ((Shore.page A i).length+1))=some u at e
    have len : (Shore.page A i).length=prefixSize A+(Shore.total A i).length :=
      pair_length _ _
    rw [index,len,ite_eq_right (by omega),Nat.add_sub_cancel_left] at e
    exact (Option.some.inj e).symm
  apply diff
  rw [List.getElem?_eq_none indexEq.ge,List.getElem?_eq_none ((equal_payload A same).symm.trans_le indexEq.ge)]

theorem transport_home (same : Same A i j) (label : Head.home A i r)
    (ok : demand (Shore.page A i) c r) : demand (Shore.page A j) c r := by
  obtain ⟨C,rfl⟩ := Head.typed label ok
  have test := init A same C (r:=r) (a:=Head.startPair (Select.packet A i)) label (blank A same)
  rw [demand_iff,On,←test]
  exact (demand_iff A _ _ _).mp ok

theorem home (same : Same A i j) (start : Head.home A i r) (other : Head.home A j s) (c : W) :
    demand (Shore.page A i) c r ↔ demand (Shore.page A j) c s :=
  ⟨fun h => Head.transfer ((names A same).mp start) other (transport_home A same start h),
    fun h => Head.transfer ((names A same).mpr other) start (transport_home A same.symm other h)⟩

theorem home_id (same : Same A i j) (start : Head.home A i r) (c : W) :
    demand (Shore.page A i) c r ↔ demand (Shore.page A j) c r :=
  home A same start ((names A same).mp start) c

theorem syntactic (real : Shore.real A i) (big : 131072≤(Shore.page A i).length)
    (one : Fault (Shore.page A i) c s) : ∃ C : RawCircuit, c=C.encode := by
  have dom : Shore.page A i∈Shore.dom := NativeSafety.uniformCompactDomain_own A i
  obtain ⟨T,core⟩ := core_exists dom (Shore.no real)
  obtain ⟨L,h⟩ := Head.real_test real big
  obtain ⟨r,⟨_,label⟩,_⟩ := Head.unique (C:=L) h core
  have notHere : r∉forcedSet (Shore.page A i) :=
    init_outside dom (Shore.no real) (Head.spelling label).1
  have ne : r≠s := fun eq => notHere (eq.symm ▸ member.mpr (compulsory one))
  exact Head.typed label ((one.pass dom _).mpr ne)

end
end CoastlineQ.Own.Cube.Migrate
#print axioms CoastlineQ.Own.Cube.Migrate.home
#print axioms CoastlineQ.Own.Cube.Migrate.syntactic
