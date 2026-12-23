import SensitivityBarrier
import SensitivityWrite

/-! A concrete retraction on the full ticket words. When beta
is high, erase the switch only. Otherwise use X0 to synchronize
the chain and choose zero on each optional second wire. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def project (n : ℕ) (u : TotalAssignment) : TotalAssignment :=
  if u (B n) then set (page n) false u else fill n (value n u) u
def action (n : ℕ) (x : Bits) := encode (page n) (project n (Assignment.get x))

theorem returnable (g : valid n true u) (t : u (B n)=true) :
    valid n false (set (page n) false u) := by
  obtain ⟨f,k⟩ := g
  refine ⟨?_,at_mode _ _ _,by rw [payload];exact k.2⟩
  obtain ⟨p,⟨a,b,c,d,_⟩,v⟩ := (reads _ _).mp f
  rw [reads,at_mode,payload]
  exact ⟨previous p _,⟨a,b,c,d,fun _ _ => t⟩,v⟩
theorem holds (e : 0<n) (g : valid n true a) : valid n false (project n a) := by
  unfold project;split
  · exact returnable g (by assumption)
  exact lower e g _

theorem beta (g : valid n false u) : u (B n)=true :=
  (Fibre.Top.exact.mp (left g)).1.2.2.2.1
theorem direct (e : 0<n) (g : valid n false a) (i : ℕ) (l : i∉lastSet n) :
    fill n (value n a) a i=a i := by
  by_cases z : i=N n
  · subst i;rw [fill,ite_eq_left rfl];exact g.2.1.symm
  by_cases b : i=B n
  · subst i;rw [fill,ite_eq_right z,ite_eq_left rfl];exact (beta g).symm
  have f := pinned (left g)
  by_cases h : i∈dataSet n
  · obtain ⟨j,s,rfl⟩ := mem_image.mp h
    rw [data (Nat.le_of_lt_succ (mem_range.mp s))]
    exact (f _ (Nat.le_of_lt_succ (mem_range.mp s))).symm
  by_cases k : i∈firstSet n
  · obtain ⟨j,s,rfl⟩ := mem_image.mp k
    rw [first e (mem_range.mp s)]
    exact (reason f (left g) j (mem_range.mp s)).1.symm
  rw [fill,ite_eq_right z,ite_eq_right b,ite_eq_right h,ite_eq_right k,ite_eq_right l]

theorem fixes_all (e : 0<n) : fixes n (action n) := by
  intro u h
  let y := set (page n) true u
  have b : B n<size (page n) := by
    have g := top_width (page n)
    unfold B N size;omega
  have z : B n≠N n := by unfold B;omega
  have k : Assignment.get (encode (page n) y) (B n)=true :=
    (Assignment.ofFn_get _ b).trans ((away z).trans (beta h))
  apply encode_eq
  intro i l
  rw [project,ite_eq_left k]
  by_cases t : i=N n
  · subst i;exact (at_mode _ _ _).trans h.2.1.symm
  exact (away t).trans ((Assignment.ofFn_get _ l).trans (away t))
theorem restores (e : 0<n) : restorer n (action n) :=
  ⟨fun a p => emits (holds e (exact (emits p))),fixes_all e⟩

theorem two (e : 0<n) (h : fixes n R) : seesBoth n R := by
  intro b
  let a := Assignment.get (issue (page n) true Single.high)
  have u : valid n true a := Sensitivity.exact (high_ticket (clean n))
  have v := lower e u b
  exact ⟨_,lift v,(anchored e h v).trans (data (Nat.zero_le _))⟩
theorem necessity (e : 0<n) (r : restorer n R) : badEdge n R :=
  unavoidable e r.1 (two e r.2)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
