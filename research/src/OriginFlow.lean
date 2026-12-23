import OriginPivot

/-! Restore just one member of a minimal certificate. The first tick at which the target can be derived is its original timestamp minus the restored timestamp. Other old rows are still required in full. -/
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

variable {D : Finset Bits} {y : Bits}

def unfoldFrom (P : Packet) (X : Set Bits) : ℕ → Set Bits
  | 0 => X
  | h+1 => unfoldFrom P X h ∪ H P (unfoldFrom P X h)
theorem initial (P : Packet) (S : Set Bits) (h : ℕ) : S ⊆ unfoldFrom P S h := by
  induction h with
  | zero => exact Set.Subset.rfl
  | succ h ih => exact fun _ u => Or.inl (ih u)

theorem causal (r : stable P A) (d : bounded P)
    (f : z∈unfoldFrom P (insert y A) h) (u : z∉A) :
    degree P z≤degree P y+h := by
  induction h generalizing z with
  | zero =>
    have e := (Set.mem_insert_iff.mp f).resolve_right u
    rw [e,Nat.add_zero]
  | succ h ih =>
    rcases f with f|f
    · exact (ih f u).trans (by omega)
    obtain ⟨w,g,b,l⟩ := parent f (B:=A) (fun p => u (r p))
    have := one_earlier d l
    have := ih g b
    omega

def chain (P : Packet) (A : Set Bits) (D : Finset Bits) (y z : Bits) (h : ℕ) :=
  ∃ f : ℕ → Bits, f 0=y ∧ f h=z ∧
    (∀ i≤h, f i∈D ∧ degree P (f i)=degree P y+i) ∧
    ∀ i<h, pivot P A D (f i) (f (i+1))

theorem directs (d : bounded P) (k : stable P A)
    (p : irred P A {z} D) (u : y∈D) :
    chain P A D y z (degree P z-degree P y) := by
  suffices main : ∀ h : ℕ, ∀ v∈D, degree P v+h=degree P z → chain P A D v z h by
    have l := height d p.1 u
    exact main _ y u (by omega)
  intro h
  induction h with
  | zero =>
    intro v a e
    have b : v∈({z} : Set Bits) := by
      by_contra bad
      obtain ⟨w,g⟩ := next_tick k p a bad
      have := height d p.1 g.2.1
      have := pivot_time d g
      omega
    have q := Set.mem_singleton_iff.mp b
    exact ⟨fun _ => v,rfl,q,fun i f => ⟨a,by rw [Nat.eq_zero_of_le_zero f];rfl⟩,fun _ e => by omega⟩
  | succ h ih =>
    intro v a e
    have b : v∉({z} : Set Bits) := by
      intro g
      rw [Set.mem_singleton_iff.mp g] at e
      omega
    obtain ⟨w,t⟩ := next_tick k p a b
    have q := pivot_time d t
    obtain ⟨f,x,l,j,r⟩ := ih w t.2.1 (by omega)
    let g := fun i : ℕ => match i with | 0 => v | i+1 => f i
    refine ⟨g,rfl,l,?_,?_⟩
    · rintro (_|i) s
      · exact ⟨a,rfl⟩
      obtain ⟨u,h⟩ := j i (by omega)
      exact ⟨u,by change degree P (f i)=_;omega⟩
    rintro (_|i) s
    · change pivot P A D v (f 0)
      rw [x];exact t
    exact r _ (by omega)

theorem avalanche (f : chain P A D y z h) (l : h≤k) :
    z∈unfoldFrom P (liftOne A D y) k := by
  obtain ⟨g,e,r,_,w⟩ := f
  have step : ∀ i≤h, g i∈unfoldFrom P (liftOne A D y) i := by
    intro i
    induction i with
    | zero => intro _;rw [e];exact Set.mem_insert _ _
    | succ i ih =>
      intro a
      have b := ih (by omega)
      have sub : liftOne A D (g i) ⊆ unfoldFrom P (liftOne A D y) i := by
        intro t m
        rcases Set.mem_insert_iff.mp m with u|v
        · rw [u];exact b
        exact initial _ _ i (Set.mem_insert_of_mem _ v)
      exact Or.inr (mono _ sub (all_other (w _ a)))
  induction k,l using Nat.le_induction with
  | base => rw [←r];exact step _ le_rfl
  | succ _ _ ih => exact Or.inl ih

theorem exact_clock (d : bounded P) (k : stable P A)
    (p : irred P A {z} D) (u : y∈D) :
    z∈unfoldFrom P (liftOne A D y) h ↔ degree P z-degree P y≤h := by
  refine ⟨fun e => ?_,avalanche (directs d k p u)⟩
  have v : z∉remove A D := fun g => g.2 (p.1.2.2 z (Set.mem_singleton _) g.1)
  have n := causal p.1.2.1 d e v
  omega

end
end CoastlineQ.Own.Origin
