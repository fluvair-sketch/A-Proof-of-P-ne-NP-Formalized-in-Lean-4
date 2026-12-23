import RingCharge

/-! A direct yes/no control on two generated K15 boards. They
differ by one source polarity. All four two-bit addresses pass the
first check. At 11 only, the answer to the robust question changes.
The outer existential therefore has an actual choice to make. -/
namespace Elevator.Circuit.Demo
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def source (b : Bool) : CNF := [[⟨false,0⟩,⟨false,1⟩,⟨b,1⟩]]
def board (b : Bool) := Static.pack (source b) 2
def address (z : Port) : W := [z.1,z.2]

theorem fit (b : Bool) : 2≤(source b).encode.length := by
  simp only [source,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  decide

theorem instance_at (b : Bool) : Shores.linked (board b) ∧
    ∀ a, Stars.vertex (board b) a ↔ a.length=2 := by
  have len := Stars.fixed_length (source b) 2
  refine ⟨?_,len⟩
  intro a v
  have e := (len a).mp v
  have t := Cut.read_cut (source b) 2 (fit b) (by decide) a e
    SecondExchange.odd_k15 SecondExchange.odd_k15
  unfold board
  rw [Static.base_pack]
  exact ⟨(Static.valid_iff _ _ (fit b) (by decide) a).mpr e,
    ((Static.full _ _ (fit b) (by decide)).1 a e).2.2.1,
    Cut.address _ _ (fit b) a e,t.2.2.2.2.2.1⟩

theorem valid (b : Bool) (z : Port) : Static.valid (board b) (address z) :=
  ((instance_at b).1 _ (((instance_at b).2 _).mpr rfl)).1

theorem inside (b : Bool) (z : Port) (α : TotalAssignment) (p : TapeCuts.fits (address z) α) :
    CNF.evalTotal α (source b)=true ↔ b=true ∨ z≠(true,true) := by
  have e : α 0=z.1 := p 0 (by simp [address])
  have f : α 1=z.2 := p 1 (by simp [address])
  simp only [source,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,
    List.any_cons,List.any_nil,Lit.evalTotal,e,f]
  rcases z with ⟨u,v⟩
  cases u <;> cases v <;> cases b <;> decide

theorem lift (b : Bool) (z : Port) :
    Stars.live (board b) (address z) ↔ b=true ∨ z≠(true,true) := by
  rw [board,Stars.support _ 2 (fit b) _ rfl]
  refine ⟨fun ⟨α,s,h⟩ => (inside _ _ _ s).mp h,fun h => ?_⟩
  have t : TapeCuts.fits (address z) (TapeCuts.value (address z)) := fun _ _ => rfl
  exact ⟨_,t,(inside _ _ _ t).mpr h⟩

theorem table (b : Bool) (z : Port) :
    (completeAt (board b) (address z) ↔ b=false ∧ z=(true,true)) ∧
    (twoSides (board b) (address z) ↔ b=true ∨ z≠(true,true)) ∧
    (Static.value (Static.base (board b)) (address z)=1 ↔ b=false ∧ z=(true,true)) := by
  have v := (instance_at b).2 (address z) |>.mpr rfl
  obtain ⟨t,p,q⟩ := on_linked (instance_at b).1 v
  have yes := t.trans (lift b z)
  have eq : completeAt (board b) (address z) ↔ b=false ∧ z=(true,true) := by
    rw [(at_address (valid b z)).1,yes]
    cases b <;> simp
  exact ⟨eq,yes,q.symm.trans eq⟩

theorem four {a : W} (l : a.length=2) : ∃ z, a=address z := by
  match a with
  | [] => contradiction
  | [_] => simp at l
  | [x,y] => exact ⟨(x,y),rfl⟩
  | _::_::_::_ => simp at l

theorem control (b : Bool) :
    board b∈localPair ∧ (board b∈closed ↔ b=false) := by
  refine ⟨(local_iff _).mpr ⟨_,valid b (false,false)⟩,?_,fun e =>
    ⟨_,(table b (true,true)).1.mpr ⟨e,rfl⟩⟩⟩
  rintro ⟨a,h⟩
  obtain ⟨z,rfl⟩ := four (((instance_at b).2 a).mp h.1.1)
  exact ((table b z).1.mp h).1

theorem split {G : W → W} (g : Compile G) {σ : Port → Port} (c : cycle σ) (b : Bool) :
    board b∈endpointOnly G σ ∧ (board b∈fullTour G σ ↔ b=false) ∧
      (board b∈obstruction G σ ↔ b=true) := by
  rw [endpoint_eq g,tour_eq g c,opposite_problem g c,Set.mem_compl_iff,(control b).2]
  exact ⟨(control b).1,Iff.rfl,by cases b <;> decide⟩

set_option maxRecDepth 8192 in
theorem shared_shape :
    (board false).length=(board true).length ∧
    (Static.formula (source false) 2).Is3CNF ∧ (Static.formula (source true) 2).Is3CNF := by
  refine ⟨?_,Static.three _ _,Static.three _ _⟩
  rw [board,board,Static.pack,Static.pack,pair_length,pair_length,
    Static.formula_length,Static.formula_length]
  have eq : (Pinned.exact3 (source false)).encode.length =
      (Pinned.exact3 (source true)).encode.length := by
    simp only [Pinned.exact3,Pinned.gated,Pinned.units,Pinned.inner,Pinned.translate,
      source,List.map_cons,List.map_nil,List.cons_append,List.nil_append,CNF.to3Aux,
      Clause.mapVar,Clause.to3CNF,Lift.unitClause,Pinned.tail,CNF.length_encode,
      Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.mapVar]
    all_goals rfl
  rw [eq]

end
end Elevator.Circuit.Demo
#print axioms Elevator.Circuit.Demo.table
#print axioms Elevator.Circuit.Demo.control
#print axioms Elevator.Circuit.Demo.split
#print axioms Elevator.Circuit.Demo.shared_shape
