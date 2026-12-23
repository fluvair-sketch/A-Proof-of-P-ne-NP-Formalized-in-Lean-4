import OriginFlow

/-! The causal order on indispensable deletions is the order of one-word rederivation. The timestamp is strictly increasing off equality. Every vertex lies below the one designated ticket. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {D : Finset Bits} {y v : Bits}
theorem later (P : Packet) (S : Set Bits) (h : ℕ) :
    unfoldFrom P S h ⊆ unfoldFrom P S (h+1) := fun _ x => Or.inl x
theorem propagation (l : A⊆B) (h : ℕ) : unfoldFrom P A h ⊆ unfoldFrom P B h := by
  induction h with
  | zero => exact l
  | succ h ih =>
    exact fun _ p => Or.imp (fun v => ih v) (fun v => mono _ ih v) p
theorem add_clock (P : Packet) (S : Set Bits) (h k : ℕ) :
    unfoldFrom P (unfoldFrom P S h) k=unfoldFrom P S (h+k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldFrom,ih]; rfl

def before (P : Packet) (S : Set Bits) (y z : Bits) :=
  ∃ k, z∈unfoldFrom P (insert y S) k
theorem self (P : Packet) (S : Set Bits) (y : Bits) : before P S y y :=
  ⟨0,Set.mem_insert _ _⟩
theorem compose (u : before P S y v) (t : before P S v z) : before P S y z := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := t
  refine ⟨i+j,?_⟩
  rw [←add_clock]
  apply propagation _ _ b
  intro r e
  rcases Set.mem_insert_iff.mp e with f|s
  · rw [f];exact a
  exact initial _ _ i (Set.mem_insert_of_mem _ s)

theorem earlier (d : bounded P) (s : stable P S) (u : before P S y z) (e : z∉S) :
    y=z ∨ degree P y<degree P z := by
  obtain ⟨h,f⟩ := u
  induction h generalizing z with
  | zero => exact .inl ((Set.mem_insert_iff.mp f).resolve_right e).symm
  | succ h ih =>
    rcases f with v|v
    · exact ih e v
    obtain ⟨r,t,k,a⟩ := parent (B:=S) v (fun g => e (s g))
    have x := one_earlier d a
    rcases ih k t with rfl|b
    · exact .inr (by omega)
    exact .inr (by omega)

theorem antisym (d : bounded P) (s : stable P S) (a : y∉S) (b : z∉S)
    (p : before P S y z) (q : before P S z y) : y=z := by
  rcases earlier d s p b with v|v
  · exact v
  rcases earlier d s q a with w|w
  · exact w.symm
  omega

theorem peak (d : bounded P) (a : stable P A)
    (u : irred P A {z} D) (p : y∈D) : before P (remove A D) y z :=
  ⟨_,(exact_clock d a u p).mpr (le_refl _)⟩

end
end CoastlineQ.Own.Origin
