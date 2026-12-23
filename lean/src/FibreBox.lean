import FibreClear

/-! After normalization every remaining freedom is independent
on each physical coordinate. In particular the realized set of
finished assignments is closed under straight segments. -/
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

def endKey (d : Slot) (z : Bits) (u : TotalAssignment) :=
  key d z u ∧ normalized z d u

theorem same (g : settled z d u) (h : settled z d v) :
    u (Overall.N z)=v (Overall.N z) ∧ ∀ i≤8, data z u i=data z v i := by
  obtain ⟨⟨⟨_,a₀,s₀,t₀,h₀,x₀,y₀,l₀⟩,u₀,b₀,k₀⟩,_⟩ := g
  obtain ⟨⟨⟨_,a₁,s₁,t₁,h₁,x₁,y₁,l₁⟩,u₁,b₁,k₁⟩,_⟩ := h
  refine ⟨a₀.trans a₁.symm,fun i q => ?_⟩
  unfold marked at u₀ u₁
  have f : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

theorem finish_last (h : d≠peak) (f : Gate.address d.hi d.four d.two)
    (v : normalized z d a) (u : ∀ i≥base z, panel z a i=(!(beta d))) :
    test z a := by
  have k := Overall.Expand.typed z
  cases e : beta d
  · exact Overall.Expand.one_tail k (six z) (v.2.1.trans e)
      (fun _ g => (u _ g).trans (by rw [e];rfl))
  have b := (single f h).resolve_right (by rw [e];decide)
  exact Overall.Expand.zero_tail k (six z) (v.2.2.trans b)
    (fun _ g => (u _ g).trans (by rw [e];rfl))

theorem independent (h : d≠peak)
    (g : ∀ i, ∃ v, settled z d v ∧ a i=v i) : settled z d a := by
  obtain ⟨u,p,f⟩ := g (Overall.N z)
  have a₀ (i) (k : i≤8) : data z a i=data z u i := by
    obtain ⟨v,m,r⟩ := g (port z i)
    exact r.trans ((same m p).2 i k)
  have b : Overall.legal z a := by
    intro i l
    obtain ⟨v,w,t⟩ := g i
    rw [t];exact (state.mp w.1.1).1 _ l
  have t : ∀ i≥base z, panel z a i=(!(beta d)) := by
    intro i l
    obtain ⟨v,w,r⟩ := g (i+4+Overall.N z)
    exact r.trans (w.2 _ l)
  have c : key d z a := by
    obtain ⟨_,k,_⟩ := state.mp p.1.1
    refine ⟨f.trans k.1,?_⟩
    rw [Gate.marks,a₀ 7 (by decide),a₀ 8 (by decide),a₀ 3 (by decide),
      a₀ 0 (by decide),a₀ 1 (by decide),a₀ 4 (by decide)]
    exact k.2
  have m : normalized z d a := by
    rw [normalized,marked,a₀ 2 (by decide),a₀ 5 (by decide),a₀ 6 (by decide)];exact p.1.2
  have v : sets z d a := by
    rw [sets,a₀ 6 (by decide),a₀ 2 (by decide),a₀ 5 (by decide)]
    exact (state.mp p.1.1).2.2.1
  exact ⟨⟨state.mpr ⟨b,c,v,finish_last h v.1 m t⟩,m⟩,t⟩

theorem convex (e : d≠peak) (h : p∈space (settled z d)) (g : q∈space (settled z d)) (t : I) :
    line p q t∈space (settled z d) := by
  obtain ⟨u,k⟩ := along h.1 g.1 t
  refine ⟨u,fun a w => independent e (fun i => ?_)⟩
  rcases Subdivision.inherit_bit k w i with ⟨v,r,x⟩|⟨v,r,x⟩
  · exact ⟨v,h.2 _ r,x⟩
  exact ⟨v,g.2 _ r,x⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
