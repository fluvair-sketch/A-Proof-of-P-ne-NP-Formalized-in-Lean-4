import JointTranscript
import CutAlgebra

/-! A fixed Boolean graph with N left vertices and N² right vertices.
A negative label yields a left-perfect matching. A positive label removes
exactly one edge and the unique isolated left vertex is the hidden key.
The graph can be read with one query to the old Boolean K15 panel. -/
namespace BarrierRoundTrip.Matching
open Joint
open ProjectedDensity (Witness)
open Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev Right (n : ℕ) := Witness n × Witness n
def active (b : Bool) (z a : Witness n) := a ≠ z ∨ b=false
def edge (b : Bool) (z a : Witness n) (r : Right n) :=
  r.1 = a ∧ r.2 = z ∧ active b z a
def isolated (b : Bool) (z a : Witness n) := ¬∃ r, edge b z a r
def hole (b : Bool) (z : Witness n) := ∃ a, isolated b z a

theorem left {b : Bool} {z a : Witness n} {r s : Right n}
    (hr : edge b z a r) (hs : edge b z a s) : r=s :=
  Prod.ext (hr.1.trans hs.1.symm) (hr.2.1.trans hs.2.1.symm)

theorem right {b : Bool} {z a c : Witness n} {r : Right n}
    (ha : edge b z a r) (hc : edge b z c r) : a=c := ha.1.symm.trans hc.1

theorem supported (b : Bool) (z a : Witness n) :
    (∃ r, edge b z a r) ↔ active b z a :=
  ⟨fun ⟨_,h⟩ => h.2.2,fun h => ⟨(a,z),rfl,rfl,h⟩⟩

theorem unique (b : Bool) (z a : Witness n) :
    isolated b z a ↔ a=z ∧ b=true := by
  rw [isolated,supported,active]
  cases b <;> simp

theorem accepted (b : Bool) (z : Witness n) : hole b z ↔ b=true :=
  ⟨fun ⟨a,h⟩ => ((unique _ _ _).mp h).2,fun e => ⟨z,(unique _ _ _).mpr ⟨rfl,e⟩⟩⟩

/-- A slice is computed with three equality gates and a constant bit.
This is an explicit dependence on n bits of nonuniform data z and one
label b, not a uniform procedure for obtaining z or b. -/
theorem simple (b : Bool) (z a u v : Witness n) : edge b z a (u,v) ↔
    (∀ j, u j = a j) ∧ (∀ j, v j = z j) ∧ (¬ (∀ j, a j = z j) ∨ b=false) := by
  simp only [edge,active,ne_eq,funext_iff]

def next : Corner := (false,false,true)
def port (a v : Witness n) := if a=v then origin else next

theorem from_panel (b : Bool) (z a u v : Witness n) :
    edge b z a (u,v) ↔ u=a ∧ HiddenPanel.panel b z (port a v) next v = true := by
  rw [HiddenPanel.unique]
  by_cases same : v=z
  · subst v
    by_cases h : a=z
    · subst a
      cases b <;> simp [edge,active,port,HiddenPanel.route,next,origin]
    · cases b <;> simp [edge,active,port,h,HiddenPanel.route,next,origin]
  · simp [edge,same]

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

theorem read_one (i : ι) (A : Data K) (a u v : Witness n) :
    edge (A n).bit (A n).key a (u,v) ↔ u=a ∧
      Guarded.base i (panels A) (AccessGap.address (port a v) next (List.ofFn v)) = true := by
  rw [Guarded.base,AccessGap.read_cell]
  exact from_panel _ _ _ _ _

theorem exact (i : ι) (A : Data K) (x : W) (m t : ℕ) (len : x.length=m+t) :
    let d := A x.length
    (x ∈ goal A ↔ hole d.bit d.key) ∧
    (hole d.bit d.key ↔ Stack.accepts K15Code.f (AccessGap.stackAt
      (Guarded.base i (panels A)) m t)) := by
  have same : x ∈ goal A ↔ hole (A x.length).bit (A x.length).key := (accepted _ _).symm
  exact ⟨same,same.symm.trans (AccessGap.exact i (Guarded.blank K) (panels A) x m t len)⟩

end
end BarrierRoundTrip.Matching
#print axioms BarrierRoundTrip.Matching.unique
#print axioms BarrierRoundTrip.Matching.read_one
#print axioms BarrierRoundTrip.Matching.exact
