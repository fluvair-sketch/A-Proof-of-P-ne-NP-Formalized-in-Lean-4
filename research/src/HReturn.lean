import HJoint

/-! What is intrinsic to the original lifted ladder? Classify EVERY
function on the two incoming bits, including nonlinear return laws.
No choice of geometry is required for necessity or sufficiency. -/
namespace KnotRoundTrip.Next.Switch.Return
open TwistSeal RingPlay
open scoped Classical
noncomputable section

abbrev EndMap := Rail → Rail
def admits (n : ℕ) (T : EndMap) :=
  ∃ x : ℤ → Rail, ∃ r : ℤ → Bool,
    (∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ (n:ℤ) → ∀ a, law x r i a) ∧
    x n=T (x (-(n:ℤ)-1))

def cross (u v : Rail) (i : ℤ) := if i<0 then u else v
def side (u v : Rail) (i : ℤ) := if i=0 then u false ^^ v false else false

theorem joins {u v : Rail} (h : flux v≠flux u) (i : ℤ) (a : Bool) :
    law (cross u v) (side u v) i a := by
  rcases lt_trichotomy i 0 with l|e|r
  · simp [law,cross,side,charge,l,l.ne,show i-1<0 by omega]
  · subst i
    have bit : ((u a ^^ v a) ^^ (u false ^^ v false))=a := by
      cases a
      · exact Bool.xor_self _
      exact (by decide : ∀ x y z t : Bool, (z ^^ t)≠(x ^^ y) →
        ((y ^^ t) ^^ (x ^^ z))=true) _ _ _ _ h
    simpa [law,cross,side,charge] using bit
  simp [law,cross,side,charge,r.ne',not_lt_of_ge r.le,show ¬i-1<0 by omega]

theorem classify (n : ℕ) (T : EndMap) :
    admits n T ↔ ∃ u, flux (T u)≠flux u := by
  constructor
  · rintro ⟨x,r,h,cap⟩
    exact ⟨x (-(n:ℤ)-1),by rw [←cap];exact jump h⟩
  rintro ⟨u,h⟩
  exact ⟨cross u (T u),side u (T u),fun i _ _ a => joins h i a,
    by simp [cross,show -(n:ℤ)-1<0 by omega]⟩

def pure (T : EndMap) := ∀ u, flux (T u)=flux u
theorem obstructed (n : ℕ) (T : EndMap) : ¬ admits n T ↔ pure T := by
  rw [classify,not_exists];simp only [ne_eq,not_not,pure]

def signed (p : Equiv.Perm Bool) (flip : Rail) : EndMap := fun u a =>
  u (p a) ^^ flip a

theorem transport (p : Equiv.Perm Bool) (flip u : Rail) :
    flux (signed p flip u) = (flux u ^^ flux flip) := by
  have ne : p false≠p true := p.injective.ne Bool.false_ne_true
  have law : ∀ a b x y : Bool, ((a ^^ x) ^^ (b ^^ y))=((a ^^ b) ^^ (x ^^ y)) := by decide
  unfold signed flux
  rw [law]
  cases l : p false <;> cases r : p true <;> simp [l,r] at ne ⊢
  cases u true <;> cases u false <;> cases flip true <;> cases flip false <;> rfl

theorem signed_iff (n : ℕ) (p : Equiv.Perm Bool) (flip : Rail) :
    admits n (signed p flip) ↔ flux flip=true := by
  rw [classify]
  constructor
  · rintro ⟨u,h⟩
    rw [transport] at h
    cases e : flux flip
    · simp [e] at h
    rfl
  intro f;refine ⟨fun _ => false,?_⟩
  rw [transport,f];decide

theorem straight (n : ℕ) : ¬ admits n id :=
  (obstructed _ _).mpr (fun _ => rfl)
theorem mobius (n : ℕ) : ¬ admits n (fun u a => u (!a)) :=
  (obstructed _ _).mpr flux_swap

theorem all_permutations (n : ℕ) (p : Equiv.Perm Bool) :
    ¬ admits n (fun u a => u (p a)) := by
  refine (obstructed _ _).mpr (fun u => ?_)
  simpa [signed,flux] using transport p (fun _ => false) u

theorem joint (s t : EndMap) (a : pure s) (b : pure t) : pure (s ∘ t) :=
  fun u => (a (t u)).trans (b u)

end
end KnotRoundTrip.Next.Switch.Return
