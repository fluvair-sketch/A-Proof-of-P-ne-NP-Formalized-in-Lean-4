import OracleTicket

/-! A length-stratified positive oracle construction over an
arbitrary public oracle U. The default value used outside the
shorter-query region is provably irrelevant. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section

def layer (U A : BooleanOracle) (z : W) : Bool :=
  if z.head?=some false then U z.tail
  else decide (∃ (D : Spec) (x : W), request D x=z ∧ accepts A D x)

theorem dependency (U : BooleanOracle) {A B : BooleanOracle} (z : W)
    (h : ∀ u : W, u.length < z.length → A u=B u) : layer U A z=layer U B z := by
  unfold layer
  split
  · rfl
  apply decide_eq_decide.mpr
  refine exists_congr fun D => exists_congr fun x => and_congr_right fun e => ?_
  exact local_truth (fun t k => h t (k.trans_eq (congrArg List.length e)))

theorem layer_true (U A : BooleanOracle) (D : Spec) (x : W) :
    layer U A (request D x)=true ↔ accepts A D x := by
  have n : (request D x).head?≠some false := by simp [request]
  rw [layer,ite_eq_right n,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨D,x,rfl,h⟩⟩
  rintro ⟨E,y,e,t⟩
  obtain ⟨rfl,rfl⟩ := request_inj e
  exact t

def build (U : BooleanOracle) : BooleanOracle :=
  (measure (fun z : W => z.length)).wf.fix
    (C:=fun _ => Bool)
    (fun z prior => layer U (fun x => if h : x.length < z.length then prior x h else false) z)

theorem recursion (U : BooleanOracle) (z : W) : build U z=layer U (build U) z := by
  unfold build
  rw [WellFounded.fix_eq]
  apply dependency
  intro t h
  rw [dite_eq_left h]

theorem unique (U A : BooleanOracle) (p : ∀ z, A z=layer U A z) : A=build U := by
  funext x
  induction x using (measure (fun z : W => z.length)).wf.induction with
  | h x ih => rw [p,recursion];exact dependency U x ih

theorem public_read (U : BooleanOracle) (z : W) : build U (false::z)=U z := by
  rw [recursion];rfl

theorem closed (U : BooleanOracle) (D : Spec) (x : W) :
    build U (request D x)=true ↔ accepts (build U) D x := by
  rw [recursion];exact layer_true _ _ _ _

def reducible (A : BooleanOracle) : Set Language :=
  {L | ∃ f∈FP, ∀ x, A (f x)=true ↔ x∈L}

theorem positive (U : BooleanOracle) :
    det (build U)=nondet (build U) ∧ nondet (build U)=reducible (build U) := by
  have le : nondet (build U) ⊆ reducible (build U) := by
    intro L h
    obtain ⟨D,p⟩ := compiles h
    exact ⟨_,request_fp D,fun x => (closed _ _ _).trans (p x)⟩
  have back : reducible (build U) ⊆ det (build U) := by
    rintro L ⟨f,t,v⟩;exact join _ t v
  exact ⟨Set.Subset.antisymm (subset _) (le.trans back),
    Set.Subset.antisymm le (back.trans (subset _))⟩

end
end KnotRoundTrip.Next.OracleControl
