import HubCenter
import CenterFast

/-! A legal future board is an existentially quantified outcome,
not an input to the shared gate. Its length is bounded by the address
already being queried, even when no bound in |m| was assumed. -/
namespace KnotRoundTrip.Next.Center
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built Public best candidate ports allowed)
open Plain (sound price)
open Register (Gate)
open scoped Classical
noncomputable section
variable {g : W → W} {R : Language} {D : Gate} {m x a : W}

def different (R : Language) :=
  ∃ m x a, legal R m x ∧ a∈ports x ∧ ¬best x a ∧ covers R m a
def overlap (R : Language) :=
  ∃ m x a, legal R m x ∧ candidate x a ∧ ¬best x a ∧ covers R m a
def force (g : W → W) (R : Language) (fee : (W → W) → Gate → W → W → ℕ) :=
  ∀ D, Public D → safe g R D → ∃ m x, legal R m x ∧ 3≤fee g D m x

theorem raw (b : ∀ x, Built x (g x)) (_s : safe g R D) (_q : legal R m x) :
    3≤cost g D m x ↔ ∃ a∈ports x, ¬best x a ∧ D m a=true := by
  have t := (Turn.folded (d:=D m) (b x)).2.2.2.1
  refine t.trans ?_
  unfold Finset.Nonempty
  refine exists_congr fun a => ?_
  rw [Plain.discarded,Finset.mem_filter]
  exact and_congr_right fun v => by
    rw [(b x).2.2 _ (((b x).2.1 _).mpr (allowed.mp v)),and_comm]

theorem actual_observed (b : ∀ x, Built x (g x)) (s : safe g R D) (q : legal R m x) :
    3≤observed g D m x ↔ ∃ a, candidate x a ∧ ¬best x a ∧ D m a=true := by
  rw [observed,(Reverse.amounts (D:=atCenter D m) (b x) (s _ _ q)).2.2.1]
  refine exists_congr fun a => ?_
  rw [Reverse.active,Reverse.selected,atCenter]
  exact ⟨fun ⟨⟨t,c⟩,n⟩ => ⟨c,n,t⟩,fun ⟨c,n,t⟩ => ⟨⟨t,c⟩,n⟩⟩

/-- Positive disagreements are the exact threshold even for an
unbounded decision rule at the middle. -/
theorem robust (b : ∀ x, Built x (g x)) :
    (different R ↔ ∀ D, safe g R D → ∃ m x, legal R m x ∧ 3≤cost g D m x) ∧
    (overlap R ↔ ∀ D, safe g R D → ∃ m x, legal R m x ∧ 3≤observed g D m x) := by
  constructor
  · constructor
    · rintro ⟨m,x,a,q,v,no,h⟩ D s
      exact ⟨m,x,q,(raw b s q).mpr ⟨a,v,no,(replies b).mp s _ _ h⟩⟩
    intro h
    obtain ⟨m,x,q,c⟩ := h _ (honest b R)
    obtain ⟨a,v,no,t⟩ := (raw b (honest b R) q).mp c
    exact ⟨m,x,a,q,v,no,of_decide_eq_true t⟩
  constructor
  · rintro ⟨m,x,a,q,v,no,h⟩ D s
    exact ⟨m,x,q,(actual_observed b s q).mpr ⟨a,v,no,(replies b).mp s _ _ h⟩⟩
  intro h
  obtain ⟨m,x,q,c⟩ := h _ (honest b R)
  obtain ⟨a,v,no,t⟩ := (actual_observed b (honest b R) q).mp c
  exact ⟨m,x,a,q,v,no,of_decide_eq_true t⟩

theorem under (b : ∀ x, Built x (g x)) (r : R∈NP) (eq : P=NP) :
    Public (issued R) ∧ safe g R (issued R) ∧
    (force g R cost ↔ different R) ∧ (force g R observed ↔ overlap R) := by
  have p := uniform r eq
  have u := honest b R
  refine ⟨p,u,⟨?_,fun h d _ => (robust b).1.mp h d⟩,
    ⟨?_,fun h d _ => (robust b).2.mp h d⟩⟩
  · intro h
    obtain ⟨m,x,q,c⟩ := h _ p u
    obtain ⟨a,v,no,t⟩ := (raw b u q).mp c
    exact ⟨m,x,a,q,v,no,of_decide_eq_true t⟩
  intro h
  obtain ⟨m,x,q,c⟩ := h _ p u
  obtain ⟨a,v,no,t⟩ := (actual_observed b u q).mp c
  exact ⟨m,x,a,q,v,no,of_decide_eq_true t⟩

end
end KnotRoundTrip.Next.Center
