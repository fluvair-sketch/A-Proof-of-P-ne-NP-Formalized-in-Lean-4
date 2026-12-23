import OwnCubeOriginRevisit

/-! Read/retention tradeoff on genuine equal-length continuations.
Keeping the last n-r choices fixed still leaves 2^r possible
boundary states, unless a run must return into the first r rows. -/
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

open Feedback.Native (chooses)
open Needle (Memory)
namespace Pairs
variable {p : Bits} {n k r b : ℕ} {T : Finset Bits} {F : Bits → Bits}
    {M : TM k} {U : ℕ → ℕ} (P : Pairs p n)

def extend (n : ℕ) (x : Input r) (i : Fin n) : Bool :=
  if l : i.val<r then x ⟨i.val,l⟩ else false

theorem extend_inj (le : r≤n) : Function.Injective (extend (r:=r) n) := by
  intro x y e
  funext i
  have same := congrFun e (Fin.castLE le i)
  simpa only [extend,Fin.val_castLE,i.isLt,dite_true,Fin.eta] using same

theorem tail_eq (x y : Input r) :
    (P.first (extend n x)).drop r=(P.first (extend n y)).drop r := by
  apply List.ext_getElem (by rw [List.length_drop,List.length_drop,P.size,P.size])
  intro i hx hy
  simp only [first,List.getElem_drop,List.getElem_ofFn,extend,
    dite_eq_right (show ¬r+i<r by omega)]

theorem divide (core : Core p T) (le : r≤n) (x : Input n) (i : Fin n) :
    ∃ head : Bits, head.length=bodyStart n T+r*Shore.width p ∧
      P.data x i T=head++((P.first x).drop r).flatten++(P.rest i T).flatten := by
  let L := (P.first x).take r
  have typed : Feedback.Native.widthOK p L :=
    fun _ m => P.typed x _ (List.mem_of_mem_take m)
  refine ⟨Inspect.front (rows n T) L,?_,?_⟩
  · rw [Inspect.front,List.length_append,delimit_length,List.length_replicate,Inspect.flat typed]
    have sz : L.length=r := by rw [show L=(P.first x).take r from rfl,List.length_take,
      P.size,min_eq_left le]
    rw [sz];rfl
  rw [P.shape x i core,Inspect.front,Inspect.front,List.append_assoc _ L.flatten,
    ←List.flatten_append]
  unfold L
  rw [List.take_append_drop]

theorem early_bit (core : Core p T) (le : r≤n) (x y : Input r) (i : Fin n) (l : ℕ)
    (diff : (P.data (extend n x) i T)[l]?≠(P.data (extend n y) i T)[l]?) :
    l<bodyStart n T+r*Shore.width p := by
  obtain ⟨a,sa,ea⟩ := P.divide core le (extend n x) i
  obtain ⟨b,sb,eb⟩ := P.divide core le (extend n y) i
  by_contra! high
  apply diff
  rw [ea,eb,P.tail_eq x y,List.append_assoc,List.append_assoc,
    List.getElem?_append_right (sa.trans_le high),List.getElem?_append_right (sb.trans_le high),sa,sb]

variable {P : Pairs p n} (C : Cut P T M)

def Returns (C : Cut P T M) (r : ℕ) :=
  ∃ (x y : Input r) (i : Fin n), x≠y ∧ (extend n x i≠extend n y i) ∧
    C.record (extend n x)=C.record (extend n y) ∧ Revisit C (extend n x) (extend n y) i r

theorem Cut.dichotomy (core : Core p T) (choice : chooses F) (run : M.ComputesInTime F U)
    (le : r≤n) : Function.Injective (C.record ∘ extend (r:=r) n) ∨ Returns C r := by
  by_cases sep : Function.Injective (C.record ∘ extend (r:=r) n)
  · exact .inl sep
  unfold Function.Injective at sep
  push Not at sep
  obtain ⟨x,y,same,ne⟩ := sep
  have test : ∃ i, extend n x i≠extend n y i := by
    by_contra! no
    exact ne (extend_inj le (funext no))
  obtain ⟨i,diff⟩ := test
  exact .inr ⟨x,y,i,ne,diff,same,C.return_at _ _ i core choice run same diff
    (P.early_bit core le x y i)⟩

def Stores (C : Cut P T M) (b : ℕ) :=
  ∃ encode : Input n → Fin b → Bool, ∃ decode : (Fin b → Bool) → Memory M,
    ∀ x, decode (encode x)=C.record x

theorem Cut.trade (core : Core p T) (choice : chooses F) (run : M.ComputesInTime F U)
    (space : Stores C b) (small : b<n) : Returns C (b+1) := by
  rcases C.dichotomy core choice run small with one|yes
  · obtain ⟨enc,dec,read⟩ := space
    have inj : Function.Injective (enc ∘ extend (r:=b+1) n) := by
      intro x y e
      apply one
      simp only [Function.comp_apply,←read]
      exact congrArg dec e
    have size := Fintype.card_le_of_injective _ inj
    simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at size
    exact (Nat.not_succ_le_self _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size)).elim
  exact yes

theorem Returns.distance (h : Returns C r) (le : r≤n) :
    ∃ x : Input n, ∃ i d l, (n-r)*Shore.width p<d ∧
      l<bodyStart n T+r*Shore.width p ∧
      Read M p (P.data x i T) (C.clock x+d) l := by
  obtain ⟨x,y,i,_,_,_,d,l,_,_,early,_,cost,real,_⟩ := h
  refine ⟨extend n x,i,d,l,?_,early,real⟩
  have sum : (n-r)*Shore.width p+r*Shore.width p=n*Shore.width p := by
    rw [←Nat.add_mul,Nat.sub_add_cancel le]
  unfold border at cost
  omega

end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Cut.dichotomy
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Cut.trade
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Returns.distance
