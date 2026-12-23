import CapWitness

/-! The marginals of every old and every new coordinate, even Z,
survive the change. The last row convention and the fixed point
are identical. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}

theorem extend (c : clean z) (d r : Bool) :
    supported (emit d z) (N z) r := by
  let v := Expand.sample r
  have h : valid d z v := by
    have s : v 3=false := by simp [v,Expand.sample]
    have q : 6≤Expand.start (challenge z) := le_max_left _ _
    refine ⟨fun k => ?_,fun t => ?_,.inr (by simp [v,Expand.sample]),
      Expand.zero_tail (Expand.typed z) q s ?_⟩
    · simp [v,Expand.sample] at k
    · simp [v,Expand.sample] at t
    intro i l;exact decide_eq_false (by omega)
  have p := highest c
  let a := join z (Overall.best z) v
  rw [emit,semantic (typed _ _)]
  refine ⟨a,(meaning _ _ _).mpr ?_,?_⟩
  · have g : inside z a=v := Expand.read_all _ _ _
    refine ⟨transfer p (fun _ u => ite_eq_left u),g.symm ▸ h,?_⟩
    exact fun _ _ _ u => ite_eq_left u
  rw [←Fold.first z a,show inside z a=v from Expand.read_all _ _ _];simp [v,Expand.sample]

theorem others (h : i≠N z) (d r : Bool) :
    supported (emit d z) i r ↔ supported (Expand.emit d z) i r := by
  constructor
  · rintro ⟨w,p,a⟩
    refine ⟨flip d z w,(equivalence d z _).mpr ?_,?_⟩
    · rw [twice d z];exact p
    rw [rest _ _ _ h];rw [same] at a;exact a
  rintro ⟨w,p,a⟩
  refine ⟨_,(equivalence d z _).mp p,?_⟩
  rw [rest _ _ _ h,same];exact a

theorem all (z : W) (d : Bool) : Overall.same (emit d z) (Expand.emit d z) := by
  intro i r
  by_cases k : i=N z
  · subst i
    rw [Expand.one_bit]
    exact ⟨fun t => ⟨(truth _ _).mp ((solution _ _).mp ⟨_,t⟩),fun f => (lt_irrefl _ f).elim⟩,
      fun v => extend v.1 _ _⟩
  exact others k _ _

theorem reentry (x : W) (d : Bool) : compress (emit d (compress x))=compress x :=
  (factors (all _ _)).trans (Expand.fixed_point _ _)

def play (recoded d : Bool) (z : W) := if recoded then emit d z else Expand.emit d z
def stream (x : W) : List (Bool×Bool) → W
  | [] => x
  | (r,d)::s => stream (play r d (compress x)) s

theorem frozen (x : W) (s : List (Bool×Bool)) : compress (stream x s)=compress x := by
  induction s generalizing x with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨r,d⟩ := p
    rw [stream,ih,play];split
    · exact reentry _ _
    exact Expand.fixed_point _ _
end
end KnotRoundTrip.Next.Overall.Cap
