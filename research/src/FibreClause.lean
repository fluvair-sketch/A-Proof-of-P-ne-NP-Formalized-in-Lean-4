import FibreRegular

/-! Exact clause-indexed presentation at the peak. Both guards
are high there. Fresh split variables, even the first pair, are
outside every source variable position. -/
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

namespace Top
variable {x y w : Lit}
def held (z : Bits) (a : TotalAssignment) :=
  Overall.legal z a ∧ key peak z a ∧ data z a 2=true ∧ data z a 5=true ∧ data z a 6=true

theorem exact : ok z peak a ↔ held z a ∧ test z a := by
  rw [state]
  have f : sets z peak a ↔ data z a 2=true ∧ data z a 5=true ∧ data z a 6=true := by
    simp only [sets,peak,Gate.address,alpha,beta,omegaBit]
    grind
  rw [f,held]
  tauto

def value (a : TotalAssignment) (x : Lit) := a (x.var+6)=x.sign
def block (a : TotalAssignment) (n : ℕ) (x y w : Lit) :=
  (value a x ∨ a n=true) ∧
  (a n=false ∨ value a y ∨ a (n+1)=true) ∧
  (a (n+1)=false ∨ value a w)
def blocks (φ : CNF) (a : TotalAssignment) (n : ℕ) :=
  ∀ i x y w, φ[i]?=some [x,y,w] → block a (n+2*i) x y w

theorem first (e : a 3=true) (v : a 2=true) :
    zone ([x,y,w]::φ) n a ↔ block a n x y w ∧ zone φ (n+2) a := by
  rw [zone,Overall.Expand.split]
  simp only [block,value,zone,e,v,Bool.true_eq_false,false_or,or_false,
    Lit.evalTotal,Lit.mapVar,beq_iff_eq,and_assoc]

theorem split (h : φ.Is3CNF) (e : a 3=true) (v : a 2=true) :
    zone φ n a ↔ blocks φ a n := by
  induction φ generalizing n with
  | nil => simp [zone,blocks,CNF.to3Aux,family,CNF.evalTotal]
  | cons c t ih =>
    obtain ⟨l,q⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨x,y,w,rfl⟩ := List.length_eq_three.mp l
    rw [first e v,ih q]
    constructor
    · rintro ⟨a₀,g⟩ (_|i) x₁ y₁ w₁ k
      · simp at k
        obtain ⟨rfl,rfl,rfl⟩ := k
        exact a₀
      rw [show n+2*(i+1)=n+2+2*i by omega]
      exact g _ _ _ _ k
    intro k
    refine ⟨k 0 _ _ _ rfl,fun i x y w g => ?_⟩
    rw [show n+2+2*i=n+2*(i+1) by omega]
    exact k (i+1) x y w g

abbrev task (z : Bits) := Overall.Expand.challenge z
theorem phase : ok z peak u ↔ held z u ∧ blocks (task z) (panel z u) (base z) := by
  rw [exact]
  exact and_congr_right fun t => split (Overall.Expand.typed z) t.2.2.2.2 t.2.2.2.1

def addr (z : Bits) (i : ℕ) := i+4+Overall.N z
def raw (z : Bits) (x : Lit) := addr z (x.var+6)
def aux (z : Bits) (i : ℕ) := addr z (base z+2*i)
theorem distinct (h : (task z)[i]?=some [x,y,w]) :
    raw z x<aux z i ∧ raw z y<aux z i ∧ raw z w<aux z i := by
  have e := List.mem_of_getElem? h
  have g := Overall.Cap.large (task z) _ e
  have d (r : Lit) (k : r∈[x,y,w]) : raw z r<aux z i := by
    have v : r.var+6<base z := g _ k
    unfold raw aux addr;omega
  exact ⟨d _ (by simp),d _ (by simp),d _ (by simp)⟩
end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
