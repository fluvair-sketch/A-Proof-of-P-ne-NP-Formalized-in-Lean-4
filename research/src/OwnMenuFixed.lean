import OwnMenuGather
import OwnRealAuthorFixed

/-! The ordinary reset and publish machine has a single fixed
author state. Its number is chosen once and for all. The expanded
allowance has a necessary price on the short input clock. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j c : ℕ} {A : TM j} {q : (machine A).toTM.Q} {T : ℕ → ℕ}

structure Fixed (A : TM j) (q : (machine A).toTM.Q) (T : ℕ → ℕ) (c : ℕ) : Prop where
  positive : 0<c
  exactRun : Pace.Exact (question (Contest.allowance c)) A T
  modest : Growth.modest T
  norm : Reset.marked A
  safe : Publish.Safe A
  event : Captures A q
  emit : Author.emits A q

theorem fixed_state (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (c : ℕ),
      Fixed (RealAuthor.sourceMachine M) (RealAuthor.fixed M) T c := by
  obtain ⟨k,M,t,b,p,r,s⟩ := choose eq
  refine ⟨k,M,t,b,p,r,s,Publish.marked (Reset.normalize M),Publish.safe (Reset.normalize M),
    ?_,RealAuthor.fixed_emits M⟩
  exact fun d _ big pos _ path halt yes => RealAuthor.fixed_author M d big pos path halt yes

theorem Fixed.common (h : Fixed A q T c) : Common A q T (Contest.allowance c) :=
  gather A q h.norm h.safe h.event h.emit h.exactRun h.modest (Contest.exceeds c h.positive)

theorem Fixed.pays (h : Fixed A q T c) :
    ∃ K N, 0<K ∧ ∀ n≥N, Contest.allowance c n<K*(T n)^2 := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  obtain ⟨N,g⟩ := h.common
  obtain ⟨H,m⟩ := Contest.exceeds c h.positive
  let K := Plain.price A u p
  have pos : 0<K := by unfold K Plain.price Plain.coeff; positivity
  refine ⟨(3*K)^2,max (max N u) (max H (9*K^2+1)),by positivity,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp a
  obtain ⟨l₃,l₄⟩ := max_le_iff.mp b
  obtain ⟨x,_,len,e⟩ := (g n l₁).2 (List.replicate (spare A T (pin q.val) n) false)
    List.length_replicate
  obtain ⟨f,r,stop,_⟩ := h.exactRun ((family A).packet x)
  change A.reachesIn (T (length A x)) _ _ at r
  have price := Contest.price_one A x h.norm.1 rep (l₂.trans_eq len.symm) e.endLock r stop
  rw [len] at price
  change Contest.allowance c n<(K*(n+T n+1))^2 at price
  have longer : n<T n := by
    by_contra! short
    apply Nat.not_le_of_lt price
    calc
      _ ≤ (K*(3*n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (9*K^2)*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
      _ ≤ _ := m n l₃
  apply price.trans_le
  rw [←mul_pow,Nat.mul_comm 3 K,Nat.mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

theorem Fixed.cost (h : Fixed A q T c) :
    ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤2^(n/128) := by
  obtain ⟨K,N,_,p⟩ := h.pays
  obtain ⟨H,g⟩ := Growth.beats (2*c) (Nat.mul_pos (by decide) h.positive) (2*K) 0
  obtain ⟨U,u⟩ := h.modest
  refine ⟨max (max N H) U,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨d,e⟩ := max_le_iff.mp a
  exact ⟨TracePrice.exponential_time c h.positive (p n d) (by simpa using g n e),u n b⟩

theorem sameInk (A : TM j) (x y : Qualified A) (dir : Bool) :
    ink ((family A).packet x) dir=ink ((family A).packet y) dir := by
  have base (d u v : Bits) : (pair d u)[0]?.getD false=(pair d v)[0]?.getD false := by
    cases d <;> rfl
  unfold ink
  rw [show ((family A).packet x)[0]?.getD false=((family A).packet y)[0]?.getD false from
    base (Cylinder.desc A) (Shore.total A x.val) (Shore.total A y.val)]

theorem sameQuery (A : TM j) (q : (machine A).toTM.Q) (x y : Qualified A)
    (len : length A x=length A y) (s : ℕ) (dir : Bool) :
    nodeKey A q x s dir=nodeKey A q y s dir := by
  unfold nodeKey
  rw [sameInk A x y,Size.clock A x,Size.clock A y,len]
  rfl

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.fixed_state
#print axioms CoastlineQ.Own.Menu.Fixed.common
#print axioms CoastlineQ.Own.Menu.Fixed.cost
#print axioms CoastlineQ.Own.Menu.sameQuery
