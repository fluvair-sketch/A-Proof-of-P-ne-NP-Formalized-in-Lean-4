import CrossingSelf
import CrossingJump

/-! The vertical choice starts with the old owner's observed length and fixed description header. It selects its own actual completion uniformly, not one after seeing the attack. Both the price and the complete code stay valid from the header through the entire rest of this particular run. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
variable {F J R : Bits → Bits} {B K C : ℕ}
def Shared (M : TM j) (J : Bits → Bits) (x : Bits) :=
  ∀ t, best M x t (J (state M x t))
def Trial (M : TM j) (F J R : Bits → Bits) (B K C n t : ℕ) :=
  t<B ∧ Cylinder.overhead M≤n ∧
  seated M B K C F n (J (panelAt M n)) ∧
  ∀ x∈Cylinder.block M n, x.length=n ∧ Point M F B K C x ∧ Shared M J x ∧
    delivered M F J R x t ∧
    ∀ i≤B, state M x i=pair (List.replicate n true) (exposed M (header M) i)

theorem common_states {F : Bits → Bits} (q : Point M F B K C x) (l : i≤B) :
    state M x i=pair (List.replicate x.length true) (exposed M (header M) i) := by
  have same := before M q.fromStart l
  have e : extent M (header M) i=extent M x i := by
    clear l
    induction i with
    | zero => rfl
    | succ r ih =>
      have p := before M same (Nat.le_succ _)
      rw [extent,extent,ih p,pos_eq M p]
  have a : header M <+: x := q.horizontal.1
  have small : extent M (header M) i≤(header M).length+1 := by
    have h : extent M x i≤extent M x B := by
      apply le_of_not_gt
      intro v
      obtain ⟨s,m,n⟩ := (cover M x i _).mp v
      have k := (cover M x B (extent M x B)).mpr ⟨s,m.trans_le l,n⟩
      exact (lt_irrefl _ k)
    rw [e];exact h.trans_eq (old_cross M x q.horizontal.2.2.1).1
  obtain ⟨v,s⟩ := a
  rw [state,exposed,exposed,←e]
  have cut : x.take (extent M (header M) i-1)=(header M).take (extent M (header M) i-1) := by
    rw [←s,List.take_append_of_le_length (by omega)]
  rw [cut]

set_option maxHeartbeats 600000 in
theorem meet {b : ℕ}
    (run : M.DecidesInTime Shore.Q T) (p : contest R)
    (avail : Cylinder.overhead M≤n ∧ ∀ x∈Cylinder.block M n,
      x.length=n ∧ Point M F B K C x)
    (algo : ∀ x : Bits, Full x (F x) → Shared M J x)
    (seen : ∀ x : Bits, header M <+: x → samePast M (header M) x b ∧
      arrival M x ((header M).length+1) b)
    (l : t<b) (cut : turning M n t) :
    Trial M F J R B K C n t := by
  have selected := select avail algo
  have witness : Point M F B K C (pairFst (J (panelAt M n))) := selected.2.2.2.1
  have e := once (seen _ witness.horizontal.1).2 witness.horizontal.2.2.1
  have s := l.trans_eq e
  refine ⟨s,avail.1,selected,fun x a => ?_⟩
  obtain ⟨v,q⟩ := avail.2 x a
  have g := algo x q.vertical.2.1.1
  have r : turning M x.length t := by rw [v];exact cut
  refine ⟨v,q,g,diagonal run q s r (g t) p,fun i k => ?_⟩
  rw [common_states q k,v]

theorem intersection (eq : Complexity.P=Complexity.NP)
    (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ (F J R : Bits → Bits) (B K C N : ℕ),
      F∈FP ∧ J∈FP ∧ R∈FP ∧ printed M J∈FP ∧ contest R ∧ 0<K ∧ 0<C ∧
        ∀ n≥N, ∃ t, Trial M F J R B K C n t := by
  obtain ⟨F,B,K,C,N,f,k,c,u⟩ := black eq d w
  obtain ⟨b,A,s,t⟩ := every_length d w
  obtain ⟨J,q,h⟩ := reader eq f
  obtain ⟨R,p,r⟩ := (Shore.solutions eq).2
  refine ⟨F,J,R,B,K,C,max N A,f,q,p,print_fp M q,r,k,c,fun n l => ?_⟩
  obtain ⟨v,z⟩ := max_le_iff.mp l
  obtain ⟨t,i,a⟩ := t n z
  exact ⟨t,meet d r (u n v) (h j M) s i a⟩

end
end KnotRoundTrip.Next.Crossing
