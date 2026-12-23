import FWKernel

/-! Write one toggle per sign reversal into any chosen cell of an
accepted 8 by 8 block. Even visits to a cell cancel. A single negative
return always changes the test. No distinctness of the addresses is needed. -/
namespace FinalWeave.Kernel
open Weave.OddCube KnotRoundTrip.Next.Feedback.Native
open FinalWeave.Cube
noncomputable section

def charge (G : Panel) := parity (fun j => parity (fun i => G i j))

theorem neutral {G : Panel} (ok : SecondExchange.total K15Code.f G = 1) :
    charge G = false := by
  rw [← BarrierRoundTrip.ThreeBarriers.same_fold] at ok
  have cols := (LocalNatural.accept_iff SecondExchange.odd_k15 G).mp ok
  have all : (fun j => parity (fun i => G i j)) = (fun _ => true) :=
    funext fun j => cols j
  rw [charge,all]
  rfl

def overlay (G H : Panel) : Panel := fun i j => bitXor (G i j) (H i j)
def pulse (v : Corner × Corner) : Panel :=
  fun i j => if j = v.2 then i == v.1 else false

theorem linear (G H : Panel) :
    charge (overlay G H) = bitXor (charge G) (charge H) := by
  have e : (fun j => parity (fun i => overlay G H i j)) =
      (fun j => bitXor (parity (fun i => G i j)) (parity (fun i => H i j))) :=
    funext fun j => parity_xor (fun i => G i j) (fun i => H i j)
  rw [charge,e,parity_xor]
  rfl

theorem unit (v : Corner) : parity (fun i => i == v) = true := by
  rcases v with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> rfl

theorem toggle (v : Corner × Corner) : charge (pulse v) = true := by
  have e : (fun j => parity (fun i => pulse v i j)) = (fun j => j == v.2) := by
    funext j
    by_cases h : j=v.2
    · subst j
      simp only [pulse,ite_true,beq_self_eq_true]
      exact unit _
    simp only [pulse,ite_eq_right h,beq_eq_false_iff_ne.mpr h]
    rfl
  rw [charge,e,unit]

def trace (G : Panel) (tag : ℕ → Corner × Corner) (s : ℕ → Bool) : ℕ → Panel
  | 0 => G
  | j+1 => if s j = s (j+1) then trace G tag s j else
      overlay (trace G tag s j) (pulse (tag j))

theorem telescope (G : Panel) (tag : ℕ → Corner × Corner) (s : ℕ → Bool) (n : ℕ) :
    charge (trace G tag s n) = bitXor (charge G) (bitXor (s 0) (s n)) := by
  induction n with
  | zero =>
    rw [trace]
    exact (by decide : ∀ x y, x = bitXor x (bitXor y y)) _ _
  | succ n ih =>
    rw [trace]
    split
    · next e => rw [ih,e]
    · next e =>
      rw [linear,toggle,ih]
      exact (by decide : ∀ x y u v, u ≠ v →
        bitXor (bitXor x (bitXor y u)) true = bitXor x (bitXor y v)) _ _ _ _ e

theorem detects {w : ℕ} {a d : W → W}
    (b : KnotRoundTrip.Next.Feedback.Native.Ring w a d)
    {G : Panel} (ok : SecondExchange.total K15Code.f G = 1)
    (tag : ℕ → Corner × Corner) (g : Fin w → Bool) :
    SecondExchange.total K15Code.f (trace G tag (signAt b g) b.n) ≠ 1 := by
  intro accepted
  have e := neutral accepted
  rw [telescope,neutral ok,opposite] at e
  exact (by decide : ∀ x : Bool, bitXor false (bitXor x (!x)) ≠ false) _ e

end
end FinalWeave.Kernel
#print axioms FinalWeave.Kernel.detects
