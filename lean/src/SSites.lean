import SMotion
import ULink

/-! Two physically switched crossings, no input bits in the gate
schedule. The first and second switch involve the same two reference
strands. Contact lists are multiplied from right to left. -/
namespace KnotRoundTrip.Next.Universal.Switch
open Strand (Path)
open PNP.TriangleSimulation (Probe radius window)
open scoped Classical
noncomputable section
variable {I : Type}

def twoSites (u v : Path I) := ∃ (p q r : Path I) (a b : I), a≠b ∧
  u=p++[(a,b)]++q++[(a,b)]++r ∧
  v=p++[(b,a)]++q++[(b,a)]++r

theorem locations (r : Ways I) (L : List (Small.Test I)) (w : Path (Name I)) (l h : I → Bool) :
    twoSites (path r L w l h false) (path r L w l h true) := by
  let a : Name I ⊕ Small.Test I := .inl (.inl 0)
  let b : Name I ⊕ Small.Test I := .inl (.inl 1)
  refine ⟨Tester.includeData w++[(a,b)],Tester.trace r (during l h) L,
    [(a,b)]++Tester.trace r before L,a,b,by simp [a,b],?_,?_⟩ <;>
    simp [path,twist,Tester.includeData,a,b,List.append_assoc]

def start (c : Probe) (r : ℕ) (w : Link.Input) :=
  Net.pad (Pyramid.load (2*r)
    (Layer.paint (window (1+2*r) (PNP.TriangleSimulation.initial c.table.seed w) (-(r:ℤ))))) false
abbrev TypeAt (c : Probe) (r : ℕ) := Net.output (Pyramid.Bank c.size (2*r))
def trial (c : Probe) (r : ℕ) (u v : Link.Input) (s : Bool) :=
  number (Link.layout (TypeAt c r)) (Pyramid.program c.table.op (2*r)) (start c r u) (start c r v) s

def diagram (c : Probe) (r : ℕ) (u v : Link.Input) (s : Bool) :=
  let t := Link.layout (TypeAt c r)
  path t.through t.order (Wire.system t.route (Pyramid.program c.table.op (2*r)))
    (values (start c r u)) (values (start c r v)) s

theorem inputs (c : Probe) (r : ℕ) (u v : Link.Input) :
    twoSites (diagram c r u v false) (diagram c r u v true) := locations _ _ _ _ _

theorem agrees (c : Probe) (r : ℕ) (u v : Link.Input) (s : Bool)
    (a : radius c.degree u=r) (b : radius c.degree v=r) :
    (trial c r u v s:Small.F)=(Link.number c (if s then v else u):Small.F) := by
  rw [trial,mod11]
  cases s
  · subst r
    exact (Tally.return_count (Link.layout _) (Link.gates c u) (Link.start c u)).symm
  clear a
  subst r
  exact (Tally.return_count (Link.layout _) (Link.gates c v) (Link.start c v)).symm

theorem paired (c : Probe) (u v : Link.Input) (size : u.length=v.length) :
    let r := radius c.degree u
    twoSites (diagram c r u v false) (diagram c r u v true) ∧
    (trial c r u v false:Small.F)=(Link.number c u:Small.F) ∧
    (trial c r u v true:Small.F)=(Link.number c v:Small.F) := by
  have e : radius c.degree v=radius c.degree u := by rw [radius,radius,size]
  exact ⟨inputs _ _ _ _,agrees _ _ _ _ false rfl e,agrees _ _ _ _ true rfl e⟩

end
end KnotRoundTrip.Next.Universal.Switch
