import FibrePairs

/-! The two update rounds use the actual even/odd auxiliary
positions relative to the fresh-counter origin of the splitter. -/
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

def rail (n : ℕ) (b : Bool) : Set ℕ := {i | ∃ j, i=n+2*j+(if b then 0 else 1)}
def order (b r : Bool) := if r then !b else b
def assigned (n : ℕ) (b : Bool) (u : TotalAssignment) :=
  ∀ i∈rail n b, u i=(!b)
def changeAt (n : ℕ) (b r : Bool) (a u : TotalAssignment) :=
  ∀ i, u i=a i ∨ (i∈rail n (order b r) ∧ u i=(!b))

variable {r : Bool}
theorem early (e : i∈rail n b) : n≤ i := by
  obtain ⟨j,h⟩ := e
  omega
theorem even : n+2*j∈rail n true := ⟨j,rfl⟩
theorem odd : n+2*j+1∈rail n false := ⟨j,rfl⟩
theorem first_not : n+2*j∉rail n false := by
  rintro ⟨i,h⟩;simp at h;omega
theorem second_not : n+2*j+1∉rail n true := by
  rintro ⟨i,h⟩;simp at h;omega

theorem alter (h : changeAt n b r a u) (g : r=true → assigned n b a) (j : ℕ) :
    change b r (a (n+2*j)) (a (n+2*j+1)) (u (n+2*j)) (u (n+2*j+1)) := by
  have l := h (n+2*j)
  have k := h (n+2*j+1)
  refine ⟨l.imp_right And.right,k.imp_right And.right,?_⟩
  cases r <;> cases b
  · exact l.resolve_right fun r => first_not r.1
  · exact k.resolve_right fun r => second_not r.1
  · have f := g rfl _ (odd (j:=j))
    exact ⟨f,(k.resolve_right (fun r => second_not r.1)).trans f⟩
  have f := g rfl _ (even (j:=j))
  exact ⟨f,(l.resolve_right (fun r => first_not r.1)).trans f⟩

theorem pair (p : i∈rail n b) : i∉rail n (!b) := by
  obtain ⟨j,rfl⟩ := p
  cases b
  · exact second_not
  exact first_not
theorem cover (p : n≤ i) (b : Bool) : i∈rail n b ∨ i∈rail n (!b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  have q : n+k∈rail n true ∨ n+k∈rail n false := by
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with e|e
    · exact .inl ⟨k/2,by simp;omega⟩
    exact .inr ⟨k/2,by simp;omega⟩
  cases b
  · exact q.symm
  exact q

theorem progress (h : φ.Is3CNF) (l : 6≤n) (k : Overall.Cap.above n φ)
    (f : zone φ n a) (q : off b a) (e : changeAt n b r a u)
    (j : r=true → assigned n b a) : zone φ n u :=
  pairwise h l k f q (fun i y => (e i).resolve_right
    (fun d => (not_le.mpr y) (early d.1))) (alter e j)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
