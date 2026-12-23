import ThirdAddress
import ThirdCoast

/-! An implementation-independent criterion on the very same two
words. Widening the address cannot alter satisfiability of the body.
A complete address can nevertheless ignore a bad slice. The 16-bit
slices below recover the universal obligation with the original code. -/
namespace Elevator.Third.Slices
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Label := Fin 16 → Bool
def pins : Bits := [false,false,false,false,false,true]
def address (b : Label) := pins++List.ofFn b
def holds (f : CNF) (b : Label) :=
  Circuit.completeAt (Wide.word f 5) (address b)
def realized (f : CNF) (b : Label) :=
  ∃ β : TotalAssignment, (∀ i : Fin 16, β i.val=b i) ∧ CNF.evalTotal β f=true

theorem size (b : Label) : (address b).length=22 := by
  rw [address,List.length_append,List.length_ofFn];rfl

theorem bit (b : Label) (i : Fin 16) : TapeCuts.value (address b) (i.val+6)=b i := by
  rw [TapeCuts.value,address,List.getElem?_append_right (by change 6 ≤ i.val+6;omega),
    show pins.length=6 from rfl,Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]
  rfl

theorem possible (f : CNF) (b : Label) :
    TapeCuts.possible (Screen.source true f) (address b) ↔ realized f b := by
  constructor
  · rintro ⟨α,fit,ok⟩
    refine ⟨Screen.later α,fun i => ?_,((Screen.eval _ _ _).mp ok).2⟩
    exact (fit _ (by rw [size];omega : i.val+6<(address b).length)).trans (bit b i)
  · rintro ⟨β,low,val⟩
    let α : TotalAssignment := fun k => if k<6 then decide (k=5) else β (k-6)
    have e : Screen.later α=β := by
      funext i
      simp [Screen.later,α]
    refine ⟨α,?_,(Screen.eval _ _ _).mpr ⟨⟨rfl,rfl,rfl,rfl⟩,e.symm ▸ val⟩⟩
    intro k hk
    rw [size] at hk
    by_cases a : k<6
    · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with
        h|h|h|h|h|h <;> subst k <;> rfl
    · let i : Fin 16 := ⟨k-6,by omega⟩
      rw [show k=i.val+6 by unfold i;dsimp;omega,bit]
      exact (congrFun e i.val).trans (low i)

theorem slice (f : CNF) (b : Label) : holds f b ↔ ¬realized f b :=
  (Wide.status_at f (size b)).trans (not_congr (possible f b))

theorem cover (f : CNF) : (∀ b, holds f b) ↔ ¬f.Satisfiable := by
  constructor
  · intro h sat
    obtain ⟨β,v⟩ := (CNF.satisfiable_iff_functionSatisfiable_internal _).mp sat
    exact (slice _ _).mp (h (fun i => β i.val)) ⟨β,fun _ => rfl,v⟩
  · intro no b
    rw [slice]
    exact fun ⟨β,_,e⟩ => no ((CNF.satisfiable_iff_functionSatisfiable_internal _).mpr ⟨β,e⟩)

theorem meaning (f : CNF) :
    Wide.word f 5∈Circuit.closed ∧
    (Tail.base f∈Circuit.closed ↔ ∀ b, holds f b) :=
  ⟨(Wide.positive f).2,by rw [cover,Tail.base,Screen.language];simp⟩

/-- For every admitted packet, at the same code, all exact-width
rows pass iff every one of the designated addresses closes. -/
theorem paidRows {dom body : Language} {width : Bits → ℕ} {q : Polynomial ℕ}
    {f : Bits → Bits} (rules : CoastlineQ.Cross.Rows dom body width q)
    (red : CoastlineQ.CorrectReduction bodyᶜ q f) {p : Bits} (valid : p∈dom) (c : Bits) :
    (∀ r : Bits, r.length=width p → pair (pair p c) r∈body) ↔
    ∀ b, holds (CoastlineQ.panel f p c) b :=
  ((CoastlineQ.Cross.row_iff rules p c).trans (and_iff_right valid)).symm.trans
    ((CoastlineQ.exact_row red p c).2.2.2.2.1.symm.trans (meaning _).2)

theorem packet {dom body : Language} {width : Bits → ℕ} {q : Polynomial ℕ}
    {f : Bits → Bits} (rules : CoastlineQ.Cross.Rows dom body width q)
    (red : CoastlineQ.CorrectReduction bodyᶜ q f) (p : Bits) :
    CoastlineQ.Original dom width body p ↔
    ∃ c : Bits, c.length≤p.length^3 ∧ ∀ b, holds (CoastlineQ.panel f p c) b := by
  rw [CoastlineQ.Cross.original rules]
  refine exists_congr fun c => and_congr Iff.rfl ?_
  exact (CoastlineQ.exact_row red p c).2.2.2.2.1.symm.trans (meaning _).2

end
end Elevator.Third.Slices
#print axioms Elevator.Third.Slices.slice
#print axioms Elevator.Third.Slices.paidRows
#print axioms Elevator.Third.Slices.packet
