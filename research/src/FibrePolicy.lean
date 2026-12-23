import FibreTickets

/-! Package all tickets in one uniform FP response. The program
is fixed before the desired topology is chosen. It is called only
with the current board and a seven-bit observation. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def keyBits (s t h x y l b : Bool) : Bits := [s,t,h,x,y,l,b]
def ask (u : Bits) :=
  let w := pairSnd u
  answer (Assignment.get w 0) (Assignment.get w 1) (Assignment.get w 2)
    (Assignment.get w 3) (Assignment.get w 4) (Assignment.get w 5) (Assignment.get w 6)
    (pairFst u)
theorem uniform : ask∈FP := by
  have k (i : ℕ) : FPPred (fun z => Assignment.get (pairSnd z) i=true) :=
    FPPred.getBit pairSnd_mem_FP (UnaryFn.const i)
  let A := fun i z => Assignment.get (pairSnd z) i
  refine Gate.branch (F:=fun z a => answer a (A 1 z) (A 2 z) (A 3 z)
    (A 4 z) (A 5 z) (A 6 z) (pairFst z)) (k 0) (fun a => ?_)
  refine Gate.branch (F:=fun z b => answer a b (A 2 z) (A 3 z)
    (A 4 z) (A 5 z) (A 6 z) (pairFst z)) (k 1) (fun b => ?_)
  refine Gate.branch (F:=fun z c => answer a b c (A 3 z) (A 4 z) (A 5 z) (A 6 z) (pairFst z))
    (k 2) (fun c => ?_)
  refine Gate.branch (F:=fun z d => answer a b c d (A 4 z) (A 5 z) (A 6 z) (pairFst z))
    (k 3) (fun d => ?_)
  refine Gate.branch (F:=fun z e => answer a b c d e (A 5 z) (A 6 z) (pairFst z)) (k 4) (fun e => ?_)
  refine Gate.branch (F:=fun z f => answer a b c d e f (A 6 z) (pairFst z)) (k 5) (fun f => ?_)
  exact Gate.branch (F:=fun z g => answer a b c d e f g (pairFst z)) (k 6) fun g =>
    mem_FP_comp pairFst_mem_FP (answer_fp _ _ _ _ _ _ _)

theorem reply (s t h x y l b : Bool) (z : Bits) :
    ask (Complexity.pair z (keyBits s t h x y l b))=answer s t h x y l b z := by
  simp only [ask,pairFst_pair,pairSnd_pair];rfl
theorem exact_bit (s t h x y l : Bool) (z : Bits) (i : ℕ) (k : i≠Overall.N z) :
    Assignment.get (ask (Complexity.pair z (keyBits s t h x y l true))) i=
    Assignment.get (ask (Complexity.pair z (keyBits s t h x y l false))) i := by
  rw [reply,reply,answer,answer]
  split
  · exact equal_away _ _ k
  exact equal_away _ _ k

def delivered (z : Bits) :=
  ∀ s t h x y l, Gate.address h x y →
    (∀ b, verified z b s t h x y l (ask (Complexity.pair z (keyBits s t h x y l b)))) ∧
    (∀ i, Assignment.get (ask (Complexity.pair z (keyBits s t h x y l true))) i≠
      Assignment.get (ask (Complexity.pair z (keyBits s t h x y l false))) i ↔ i = Overall.N z)

theorem recorded (c : readyBoard z) : delivered z := by
  intro s t h x y l a
  have h₀ (b) : verified z b s t h x y l (ask (Complexity.pair z (keyBits s t h x y l b))) := by
    rw [reply];exact supplies c _ _ _ _ _ _ _ a
  refine ⟨h₀,fun i => ⟨fun g => Classical.byContradiction (fun e => g (exact_bit _ _ _ _ _ _ _ _ e)),?_⟩⟩
  rintro rfl
  rw [(h₀ true).2.1,(h₀ false).2.1];decide

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
