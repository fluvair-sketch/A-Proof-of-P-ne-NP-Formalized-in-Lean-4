import Observations

/-! The literal two-pass operation on eight bits. The typed operator is
the convolution, not the map to a 12-bit codeword. We encode only after
the second pass. A separate example tests what is lost by taking a total. -/
namespace BarrierRoundTrip.DoublePass
open LivePairs (Query yes)
open SecondExchange
open Weave.OddCube (Filling Corner conv conv_involutive conv_self conv_comm delta_conv delta conv_cancel_left)
open Weave.Cauchy (encode encode_injective)
open scoped Classical
noncomputable section

def pass (f : Filling) (q : Query) (B : Panel 7) (r : Filling) : Filling :=
  conv f (transport q B (conv f r))

theorem identity {f : Filling} (hf : Weave.OddCube.Odd f) {q : Query} {B : Panel 7}
    (h : Realizes q B) (r : Filling) :
    pass f q B r = r ∧ encode (pass f q B r) = encode r := by
  rw [pass,transport_id q B h,id_eq,conv_involutive hf]
  exact ⟨rfl,rfl⟩

/-- The converse tests all masks at once. Even the legality/length
conditions are unnecessary to characterize the Boolean relation. -/
theorem full_return {f : Filling} (hf : Weave.OddCube.Odd f) (q : Query) (B : Panel 7) :
    (∀ r, encode (pass f q B r) = encode r) ↔
      ∀ i j : Corner, yes (cell q B (e i) (e j)) ↔ j = i := by
  constructor
  · intro all i j
    let one : Filling := fun t => decide (t = j)
    have h := encode_injective (all (conv f one))
    rw [pass,conv_involutive hf] at h
    have eq := congrFun (conv_cancel_left hf h) i
    have b := Bool.eq_iff_iff.mp eq
    change projected q (B (e i)) one = true ↔ decide (i = j) = true at b
    simp only [projected,one,decide_eq_true_eq,exists_eq_left] at b
    exact b.trans eq_comm
  · intro right r
    have restore (s : Filling) : transport q B s = s := by
      funext i
      apply Bool.eq_iff_iff.mpr
      change projected q (B (e i)) s = true ↔ s i = true
      rw [projected,decide_eq_true_eq]
      constructor
      · rintro ⟨j,one,live⟩
        exact (right i j).mp live ▸ one
      · exact fun one => ⟨i,one,(right i i).mpr rfl⟩
    rw [pass,restore,conv_involutive hf]

theorem quantifiers {q : Query} {B : Panel 7} (h : Realizes q B) :
    (∀ i, ∃! j, yes (cell q B i j)) ∧ ¬ ∃ j, ∀ i, yes (cell q B i j) := by
  refine ⟨fun i => ⟨i,((h i).2 i).mpr rfl,fun j => ((h i).2 j).mp⟩, ?_⟩
  rintro ⟨j,all⟩
  have a : j = none := ((h none).2 j).mp (all none)
  have b : j = some 0 := ((h (some 0)).2 j).mp (all (some 0))
  exact (by decide : (none : Slot 7) ≠ some 0) (a.symm.trans b)

/-- Two different non-origin corners with the same K15 value. -/
def u : Corner := (false,true,false)
def v : Corner := (true,false,true)
def flip (i : Corner) : Corner := if i=u then v else if i=v then u else i

def move (B : Panel 7) : Panel 7 := fun i => B (e (flip (e.symm i)))
def remap (r : Filling) : Filling := fun i => r (flip i)

theorem moved {q : Query} {B : Panel 7} (h : Realizes q B) (r : Filling) :
    transport q (move B) r = remap r := by
  funext i
  have a := congrFun (congrFun (transport_id q B h) r) (flip i)
  simpa only [transport,move,remap,Equiv.symm_apply_apply,id_eq] using a

theorem invariant_total {q : Query} {B : Panel 7} (h : Realizes q B)
    {f : Filling} (hf : Weave.OddCube.Odd f) :
    total f (truthRow q (move B)) = 1 := by
  have eq : truthRow q (move B) = fun i j => decide (j = flip i) := by
    funext i j
    unfold truthRow cell move
    rw [Equiv.symm_apply_apply]
    exact decide_eq_decide.mpr (((h (e (flip i))).2 (e j)).trans e.injective.eq_iff)
  rw [eq,← Observations.original_fold,LocalNatural.accept_iff hf]
  unfold Weave.OddCube.Odd
  decide

theorem two_pass_control {k : ℕ} {q : Query} {B : Panel 7} (sq : Square k q B) :
    Together k q (move B) ∧
    (∀ f, Weave.OddCube.Odd f → total f (truthRow q (move B)) = 1) ∧
    transport q (move B) K15Code.f = K15Code.f ∧
    pass K15Code.f q (move B) K15Code.f = K15Code.f ∧
    pass K15Code.f q (move B) delta = delta ∧
    (∀ r, pass K15Code.f q (move B) (pass K15Code.f q (move B) r) = r) ∧
    ¬ (∀ r, encode (pass K15Code.f q (move B) r) = encode r) := by
  have pk : remap K15Code.f = K15Code.f := by
    funext ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  have pd : remap delta = delta := by
    funext ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  have inv (r : Filling) : remap (remap r) = r := by
    funext ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> rfl
  refine ⟨fun i j => sq.2.1 _ _,fun _ odd => invariant_total sq.1 odd,
    (moved sq.1 _).trans pk,?_,?_,?_,?_⟩
  · rw [pass,moved sq.1,conv_self odd_k15,pd,conv_comm,delta_conv]
  · rw [pass,moved sq.1,conv_comm K15Code.f delta,delta_conv,pk,conv_self odd_k15]
  · intro r
    simp only [pass,moved sq.1,conv_involutive odd_k15,inv]
  · intro fixed
    have bad := ((full_return odd_k15 q (move B)).mp fixed u v).mp
    have live : yes (cell q (move B) (e u) (e v)) := by
      unfold cell move
      rw [Equiv.symm_apply_apply]
      exact ((sq.1 (e v)).2 (e v)).mpr rfl
    exact (by decide : v ≠ u) (bad live)

/-- A concrete real formula witnesses the limitation. The moved
panel retains the underlying rows but no longer satisfies Realizes. -/
theorem explicit : (∀ f, Weave.OddCube.Odd f → total f (truthRow Demo.q (move Demo.A)) = 1) ∧
    ¬Realizes Demo.q (move Demo.A) := by
  have t := two_pass_control Demo.square
  exact ⟨t.2.1,fun r => t.2.2.2.2.2.2 (fun g => (identity odd_k15 r g).2)⟩

end
end BarrierRoundTrip.DoublePass

#print axioms BarrierRoundTrip.DoublePass.identity
#print axioms BarrierRoundTrip.DoublePass.full_return
#print axioms BarrierRoundTrip.DoublePass.quantifiers
#print axioms BarrierRoundTrip.DoublePass.two_pass_control
#print axioms BarrierRoundTrip.DoublePass.explicit
