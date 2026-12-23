import LevelBound

/-! A family of time lower bounds with the raw verifier and all
of its bit widths fixed. No assertion that one value of r works
against every polynomial-time bound. -/
namespace KnotRoundTrip.Next.Shore.Level
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Slim (openAt transfers scale)
open PNPBlueprint.ClockDescent.BinaryClock (log_poly_eventually_linear)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n w u H r c k d j B : ℕ} {M : TM 1} {z : Bits}

def decision (M : TM 1) (B : ℕ) (T : ℕ → ℕ) :=
  ∀ z, ∃ H≤T (List.length z), transfers M z H (decide (z∈series B))
theorem slow (M : TM 1) (r c d n : ℕ) :
    ∃ z∈dom, n≤z.length ∧
      ∀ H, transfers M z H (decide (z∈series (2*r+1))) →
        c*(z.length.size+1)^d*z.length^r<scale z.length H := by
  let X := (Slim.enter M).descOfTM
  obtain ⟨k,p⟩ := eventual r c d X.w
  obtain ⟨D,s,e,q,v⟩ := Slim.many (Slim.compile_park _ (Slim.parked M)) (max n k)
  obtain ⟨l,x⟩ := max_le_iff.mp v
  refine ⟨short D,valid_packet _,l,fun H t => lt_of_not_ge ?_⟩
  intro u
  have h : light r c d (N D) (1+1+H) := u
  have a : transfers D.toTM (short D) (1+1+H) (decide (short D∈series (2*r+1))) := by
    rw [e]; exact Slim.replay t
  have z := opposite s a (p D q.le x _ h)
  simp only [ne_eq,decide_eq_true_eq] at z
  exact iff_not_self z

variable {T : ℕ → ℕ}
def near (r : ℕ) (T : ℕ → ℕ) :=
  ∃ c d n : ℕ, ∀ j≥n, scale j (T j)≤c*(j.size+1)^d*j^r

theorem native (e : decision M (2*r+1) T) : ¬near r T := by
  rintro ⟨c,d,n,l⟩
  obtain ⟨z,_,h,g⟩ := slow M r c d n
  obtain ⟨H,p,t⟩ := e z
  have k := g H t
  have v := l _ h
  unfold scale at k v;omega


end
end KnotRoundTrip.Next.Shore.Level
