import JLaurent

/-! A single disjoint union, without a witness-selection oracle.
An unnormalised weighted trace multiplies for disjoint products.
The leading signs all agree, so witness multiplicity cannot cancel. -/
namespace KnotRoundTrip.Next.Jones.Laurent
open Brunnian
open scoped Classical
noncomputable section

def base : L := ground.close.f 1
def delta : L := -(monomial 1+monomial (-1))

theorem base_eq : base=delta^5 := by
  change Matrix.trace (ground.K * (1 : Five.M L))=_
  rw [mul_one]
  simp only [Matrix.trace,Matrix.diag_apply,Five.Ground.K,Matrix.diagonal_apply_eq,
    Fintype.sum_prod_type,Fintype.sum_bool,Five.Ground.weight,Five.Ground.entry,
    Bool.false_eq_true,ite_false,ite_true]
  change _=(-(ground.u+ground.v))^5
  ring

theorem base_at : eval base= -32 := by
  rw [base_eq,delta,map_pow,map_neg,map_add,at_one,at_one]
  decide

variable {x y : L} {a b : ℤ}
theorem plus (p : Coefficient x a) (q : Coefficient y b) : Coefficient (x+y) (a+b) := by
  obtain ⟨u,e,g⟩ := p
  obtain ⟨v,f,h⟩ := q
  exact ⟨u+v,by rw [mul_add,e,f,mul_add],by rw [map_add,g,h,mul_add]⟩

theorem times (p : Coefficient x a) (y : L) : Coefficient (x*y) (a*eval y) := by
  obtain ⟨u,e,g⟩ := p
  exact ⟨u*y,by rw [←mul_assoc,e,mul_assoc],by rw [map_mul,g,mul_assoc]⟩

theorem lower (p : Coefficient x a) : eval x=0 := by
  obtain ⟨u,e,_⟩ := p
  have h := congrArg eval e
  simp [t,at_one] at h
  have two : eval 2=2 := by rw [show (2:L)=1+1 from one_add_one_eq_two.symm,map_add,map_one];rfl
  exact h.resolve_left (by rw [two];decide)

theorem nonzero (p : Coefficient x a) (ne : a≠0) : x≠0 := by
  intro e;subst x;exact ne (unique p zero)

def cash (q : Flags) := unit8*magnus 4 (emit q four 0)
theorem sum {I : Type} (S : Finset I) (q : I → Flags) :
    Coefficient (∑ i∈S, difference (q i)) (∑ i∈S, cash (q i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s off ih =>
    rw [Finset.sum_insert off,Finset.sum_insert off]
    exact plus (measured _) ih

def tensor {I : Type} (S : Finset I) (q : I → Flags) := ∏ i∈S, (base+difference (q i))
def loss {I : Type} (S : Finset I) (q : I → Flags) := tensor S q-base^S.card

theorem at_tensor {I : Type} (S : Finset I) (q : I → Flags) :
    eval (tensor S q)=(-32:ℤ)^S.card := by
  rw [tensor,map_prod]
  simp only [map_add,base_at,lower (measured _),add_zero,Finset.prod_const]

theorem product {I : Type} (S : Finset I) (q : I → Flags) :
    Coefficient (loss S q) ((-32:ℤ)^(S.card-1)*(∑ i∈S, cash (q i))) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [loss,tensor,Finset.prod_empty,Finset.card_empty,pow_zero,sub_self,
      Finset.sum_empty,mul_zero]
    exact zero
  | @insert i s off ih =>
    have step : loss (insert i s) q=difference (q i)*tensor s q+loss s q*base := by
      rw [loss,tensor,Finset.prod_insert off,Finset.card_insert_of_notMem off,pow_succ,loss,tensor]
      ring
    have e := plus (times (measured (q i)) (tensor s q)) (times ih base)
    rw [base_at,at_tensor] at e
    rw [step,Finset.sum_insert off,Finset.card_insert_of_notMem off,Nat.add_sub_cancel]
    convert e using 1
    change _=cash (q i)*_+_
    by_cases z : s.card=0
    · have empty := Finset.card_eq_zero.mp z
      subst s;simp
    obtain ⟨j,hj⟩ : ∃ j,s.card=j+1 := ⟨s.card-1,by omega⟩
    rw [hj,Nat.add_sub_cancel,pow_succ];ring

end
end KnotRoundTrip.Next.Jones.Laurent
