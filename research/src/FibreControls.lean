import FibreSweep

/-! Within a fixed observation, first reduce the side flag,
then the two enables. No upper slot is silently granted and
the original observation never changes. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start challenge)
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

def omegaBit (d : Slot) := d.side && d.tag
def alpha (d : Slot) := d.hi && d.lo
def beta (d : Slot) := (!d.mode) && omegaBit d
def panel (z : Bits) (u : TotalAssignment) := skip 3 (data z u)
def test (z : Bits) (u : TotalAssignment) :=
  CNF.evalTotal (panel z u) (Overall.Expand.core (Overall.Expand.challenge z))=true
def sets (z : Bits) (d : Slot) (u : TotalAssignment) :=
  Gate.address d.hi d.four d.two ∧
  (alpha d=true → data z u 6=true) ∧
  (omegaBit d=true → data z u 2=true) ∧
  (d.mode=false → data z u 2=true → data z u 5=true)
def marked (z : Bits) (d : Slot) (u : TotalAssignment) := data z u 2 = omegaBit d
def normalized (z : Bits) (d : Slot) (u : TotalAssignment) :=
  marked z d u ∧ data z u 5 = beta d ∧ data z u 6 = alpha d

theorem state : ok z d u ↔
    Overall.legal z u ∧ key d z u ∧ sets z d u ∧ test z u := by
  have k (g : key d z u) : enabled (u (Overall.N z)) (data z u) ↔ sets z d u := by
    obtain ⟨g,s,t,h,x,y,l⟩ := g
    simp only [sets,Gate.address,enabled,alpha,omegaBit,Bool.and_eq_true,g,s,t,h,x,y,l]
    grind
  rw [ok,reads,safe]
  exact ⟨fun ⟨⟨p,a,b⟩,e⟩ => ⟨p,e,(k e).mp a,b⟩,
    fun ⟨p,e,a,b⟩ => ⟨⟨p,(k e).mpr a,b⟩,e⟩⟩

theorem single (h : Gate.address d.hi d.four d.two) (e : d≠peak) :
    alpha d=false ∨ beta d=false := by
  by_contra! v
  have g : d=peak := by
    rcases d with ⟨b,s,t,h₁,x,y,l⟩
    simp [alpha,beta,omegaBit] at v
    simp [Gate.address] at h
    simp [peak];grind
  exact e g

def port (z : Bits) (i : ℕ) := i+1+Overall.N z
def front (z : Bits) : Set ℕ := {port z 2,port z 5,port z 6}

theorem fixed (r : V⊆front z) (e : i≠2 ∧ i≠5 ∧ i≠6) :
    data z (stamp V a u) i=data z u i := by
  have k : port z i∉V := by
    intro h
    have q := r h
    simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,port] at q
    omega
  exact ite_eq_right k

theorem keep (r : V⊆front z) (g : key d z u) : key d z (stamp V a u) := by
  have k : Overall.N z∉V := by
    intro h;have q := r h
    simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,port] at q;omega
  refine ⟨(ite_eq_right k).trans g.1,?_⟩
  rw [Gate.marks,fixed r (by decide : 7≠2 ∧ 7≠5 ∧ 7≠6),
    fixed r (by decide : 8≠2 ∧ 8≠5 ∧ 8≠6),fixed r (by decide : 3≠2 ∧ 3≠5 ∧ 3≠6),
    fixed r (by decide : 0≠2 ∧ 0≠5 ∧ 0≠6),fixed r (by decide : 1≠2 ∧ 1≠5 ∧ 1≠6),
    fixed r (by decide : 4≠2 ∧ 4≠5 ∧ 4≠6)]
  exact g.2

theorem previous (r : V⊆front z) (g : Overall.legal z u) : Overall.legal z (stamp V a u) := by
  apply Overall.transfer g
  intro i h
  apply ite_eq_right
  intro k;have q := r k
  simp only [front,Set.mem_insert_iff,Set.mem_singleton_iff,port] at q;omega
theorem guarded (r : V⊆front z) (g : test z u)
    (h : data z u 5=false → data z (stamp V a u) 5=false)
    (l : data z u 6=false → data z (stamp V a u) 6=false) :
    test z (stamp V a u) :=
  Overall.Expand.control (a:=panel z u) (b:=panel z (stamp V a u)) z l h
    (fun i k => (fixed (a:=a) (u:=u) (i:=i+3) r (by omega)).symm) g

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
