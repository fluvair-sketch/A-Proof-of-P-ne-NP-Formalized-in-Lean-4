import ShoreBoundary

/-! Any edge transport defined from a paid code and unchanged on
literal overlaps has zero holonomy provided it composes on each
paid face. No common code for the union of all faces is assumed.
This includes noncommutative structure groups. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
variable {A : TM j} {pad : ℕ} {p : Bits} {R : Bits → Bits}

open Finset
variable {G : Type} [Group G]
structure Rule (p : Bits) (E : Bits → Bits → Bits → G) : Prop where
  overlap : ∀ a b c d : Bits, c.length≤p.length^3 → d.length≤p.length^3 →
    holds p c {a,b} → holds p d {a,b} → E c a b=E d a b
  compose : ∀ a b u c : Bits, c.length≤p.length^3 → holds p c {a,b,u} →
    E c a b * E c b u=E c a u

theorem triangle (h : all_fit p) (n : 1024≤p.length) (a b u : Bits) :
    fits p {a,b,u} := by
  apply h
  have r := Nat.le_sqrt.mpr (show 32*32≤p.length from n)
  have t : 1024*32≤p.length*Nat.sqrt p.length := Nat.mul_le_mul n r
  unfold Coast.Native.limit
  exact (card_le_three (a:=a) (b:=b) (c:=u)).trans (by omega)

theorem restrict {S T : Finset Bits} (h : holds p x S) (s : T⊆S) : holds p x T :=
  fun _ t => h _ (s t)
theorem coordinatize {E : Bits → Bits → Bits → G} (h : all_fit p)
    (n : 1024≤p.length) (r : Rule p E) (root : Bits) :
    ∃ F : Bits → G, ∀ a b c : Bits, c.length≤p.length^3 → holds p c {a,b} →
      E c a b=(F a)⁻¹*F b := by
  have star (a : Bits) : fits p {root,a} := by simpa using triangle h n root root a
  choose f l s using star
  refine ⟨fun i => E (f i) root i,fun a b c t u => ?_⟩
  obtain ⟨d,k,w⟩ := triangle h n root a b
  have v := r.compose _ _ _ _ k w
  have sa : holds p d {root,a} := restrict w (by intro x; simp;tauto)
  have sb : holds p d {root,b} := restrict w (by intro x; simp;tauto)
  have ab : holds p d {a,b} := restrict w (by intro x; simp;tauto)
  change E c a b=(E (f a) root a)⁻¹*E (f b) root b
  rw [r.overlap _ _ _ _ t k u ab,r.overlap _ _ _ _ (l a) k (s a) sa,
    r.overlap _ _ _ _ (l b) k (s b) sb,←v,inv_mul_cancel_left]

inductive Walk (p : Bits) (E : Bits → Bits → Bits → G) :
    Bits → Bits → G → Prop where
  | stop (a : Bits) : Walk p E a a 1
  | cons {a b z c : Bits} {g : G} :
      c.length≤p.length^3 → holds p c {a,b} → Walk p E b z g → Walk p E a z (E c a b*g)

theorem closed {E : Bits → Bits → Bits → G} (h : all_fit p)
    (n : 1024≤p.length) (r : Rule p E) (a : Bits) (g : G) (w : Walk p E a a g) : g=1 := by
  obtain ⟨F,u⟩ := coordinatize h n r a
  have t {x y : Bits} {v : G} (j : Walk p E x y v) : v=(F x)⁻¹*F y := by
    induction j with
    | stop b => simp
    | cons b f _ ih => rw [u _ _ _ b f,ih,mul_assoc,mul_inv_cancel_left]
  rw [t w,inv_mul_cancel]
end
end KnotRoundTrip.Next.Shore
