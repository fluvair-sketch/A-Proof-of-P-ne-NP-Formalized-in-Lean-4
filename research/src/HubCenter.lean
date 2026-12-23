import CenterDefs
import P2Price

/-! Both arms start at m. There is no input argument for an old
board, no arm identifier, and no readback. R specifies which new
boards can result. x is a quantified outcome in the proof, never an
argument of the centre's shared answer D m a. -/
namespace KnotRoundTrip.Next.Center
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built Public best candidate marks ports allowed)
open Plain (sound price)
open Register (Gate)
open Finset
open scoped Classical
noncomputable section

def safe (g : W → W) (R : Language) (D : Gate) :=
  ∀ m x, legal R m x → sound x (g x) (D m)
def cost (g : W → W) (D : Gate) (m x : W) := price x (g x) (D m)

/-- Post-generation comparison by the prover. Re-evaluating the
candidate relation on a generated board is not part of the shared
machine D. Both its arguments still come from the centre. -/
def atCenter (D : Gate) (m : W) : Gate := fun _ => D m
def observed (g : W → W) (D : Gate) (m x : W) :=
  price x (g x) (Reverse.norm (atCenter D m) x)
def roots (R : Language) (m x : W) := (ports x).filter (covers R m)
def positive (R : Language) (m x : W) := (roots R m x).filter (candidate x)

variable {R : Language} {g : W → W} {D : Gate} {m x a : W}

theorem replies (b : ∀ x, Built x (g x)) :
    safe g R D ↔ ∀ m a, covers R m a → D m a=true := by
  constructor
  · rintro s m a ⟨x,p,t⟩
    exact Plain.says_no (b x) ((Thread.missing (b x) _).mpr t) _ (s m x p)
  intro d m x p a v yes
  refine ((b x).2.2 _ (((b x).2.1 _).mpr (allowed.mp v))).mpr ?_
  intro top
  exact Bool.false_ne_true (yes.symm.trans (d m a ⟨x,p,top⟩))

theorem honest (b : ∀ x, Built x (g x)) (R : Language) : safe g R (issued R) :=
  (replies b).mpr fun _ _ t => decide_eq_true t

theorem block (b : ∀ x, Built x (g x)) (s : safe g R D) (m x : W) :
    roots R m x ⊆ marks x (D m) := by
  intro a p
  obtain ⟨v,h⟩ := mem_filter.mp p
  exact mem_filter.mpr ⟨v,(replies b).mp s _ _ h⟩

theorem positive_block (b : ∀ x, Built x (g x)) (s : safe g R D) (m x : W) :
    positive R m x ⊆ Reverse.firstSet (atCenter D m) x := by
  intro a p
  obtain ⟨q,c⟩ := mem_filter.mp p
  exact Reverse.first_mem.mpr ⟨(mem_filter.mp (block b s m x q)).2,c⟩

theorem actual (R : Language) (m x : W) :
    marks x (issued R m)=roots R m x ∧
    Reverse.firstSet (atCenter (issued R) m) x=positive R m x := by
  constructor
  · ext a;simp only [marks,issued,mem_filter,decide_eq_true_iff,roots]
  ext a
  simp only [positive,roots,mem_filter,Reverse.first_mem,Reverse.selected,atCenter,
    issued,decide_eq_true_iff]
  exact ⟨fun p => ⟨⟨allowed.mpr p.2.1,p.1⟩,p.2⟩,fun p => ⟨p.1.2,p.2⟩⟩

theorem charge (b : ∀ x, Built x (g x)) (s : safe g R D) (q : legal R m x) :
    cost g D m x+1=2*(marks x (D m)).card ∧
    observed g D m x+1=2*(Reverse.firstSet (atCenter D m) x).card := by
  have c := Reverse.original (D:=atCenter D m) (b x) (s m x q)
  refine ⟨(Cube.marked_count (b x) (s m x q)).symm,?_⟩
  unfold observed;omega

/-- Exact simultaneous minima. The same table works on every arm,
even if the possible boards have different lengths. -/
theorem minimum (b : ∀ x, Built x (g x)) (q : legal R m x) :
    cost g (issued R) m x+1=2*(roots R m x).card ∧
    observed g (issued R) m x+1=2*(positive R m x).card ∧
    ∀ D, safe g R D →
      cost g (issued R) m x≤cost g D m x ∧ observed g (issued R) m x≤observed g D m x := by
  have t := charge b (honest b R) q
  rw [(actual _ _ _).1,(actual _ _ _).2] at t
  refine ⟨t.1,t.2,fun D s => ?_⟩
  have r := charge b s q
  have a := card_le_card (block b s m x)
  have c := card_le_card (positive_block b s m x)
  omega

theorem missing (b : ∀ x, Built x (g x)) (s : safe g R D) (q : legal R m x) :
    Reverse.missing (atCenter D m) x a ↔ best x a :=
  Reverse.obligatory (b x) (s m x q)

theorem witnessed :
    Reverse.returned (atCenter (issued R) m) x a ↔
      candidate x a ∧ ¬best x a ∧ covers R m a := by
  rw [Reverse.active,Reverse.selected,atCenter,issued,decide_eq_true_iff]
  tauto

end
end KnotRoundTrip.Next.Center
