import HOrder
import EPhysical

/-! The size of the protection may be chosen as any function of the
source length. Polynomial printing uses 2^n polynomially bounded.
The logical equivalence alone does not prove the universal step. -/
namespace KnotRoundTrip.Next.Universal.Hide
open PNP.TriangleSimulation (Probe radius)
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def Protected (n : ℕ) (c : Probe) (u v : Edge.W) :=
  let r := radius c.degree u
  let L := Pyramid.program c.table.op (2*r)
  let x := Switch.start c r u
  let y := Switch.start c r v
  Switch.twoSites (diagram n L x y false) (diagram n L x y true) ∧
  (count n L x y false:Small.F)=6 ∧ (count n L x y true:Small.F)=1 ∧
  (∀ k : ℕ, Cube.Low (2^n) k (difference n L x y) ↔ 2^n≤k) ∧
  ∀ a : Cube.W, a.length=2^n → a≠ones n → raw n L x y false a=raw n L x y true a

theorem same (n : ℕ) (c : Probe) (u v : Edge.W) (e : u.length=v.length) :
    Protected n c u v ↔ (Link.number c u:Small.F)=6 ∧ (Link.number c v:Small.F)=1 := by
  let r := radius c.degree u
  let w := Pyramid.program c.table.op (2*r)
  let x := Switch.start c r u
  let y := Switch.start c r v
  obtain ⟨l,h⟩ := measured n w x y
  have a : (count n w x y false:Small.F)=(Link.number c u:Small.F) := l
  have z : (count n w x y true:Small.F)=(Link.number c v:Small.F) := by
    refine h.trans ?_
    have eq : r=radius c.degree v := by simp [r,radius,e]
    unfold w y
    rw [eq];rfl
  constructor
  · intro q
    exact ⟨a.symm.trans q.2.1,z.symm.trans q.2.2.1⟩
  rintro ⟨f,g⟩
  have ne : (count n w x y false:Small.F)≠(count n w x y true:Small.F) := by
    rw [a,z,f,g];decide +kernel
  exact ⟨changed _ _ _ _,a.trans f,z.trans g,degree _ _ _ _ ne,fun _ h m => disabled _ _ _ _ h m⟩

def found (N : ℕ → ℕ) (c : Probe) (k B : ℕ) :=
  ∃ x w a b t, Complexity.SAT.ThreeSAT.Witness x w ∧ B≤x.length ∧ w.length^k≤x.length ∧
    w=a++b::t ∧ Edge.same_clock c x a b ∧
    Protected (N x.length) c (Edge.word x a) (Edge.word x (a++[b]))

theorem visible (N : ℕ → ℕ) (c : Probe) (k B : ℕ) :
    found N c k B ↔ Edge.Event c k B := by
  constructor
  · rintro ⟨x,w,a,b,t,v,l,p,e,j,r⟩
    have s := Complexity.SAT.ThreeSAT.witness_length_le _ _ v
    rw [e,List.length_append,List.length_cons] at s
    refine ⟨x,w,a,b,t,v,l,p,e,(Edge.physical _ _ _ _).mpr ⟨by omega,?_⟩⟩
    exact (same _ _ _ _ (j.1.trans j.2.1.symm)).mp r
  rintro ⟨x,w,a,b,t,v,l,p,e,r⟩
  obtain ⟨s,h⟩ := (Edge.physical _ _ _ _).mp r
  have j := Edge.even c s b
  exact ⟨x,w,a,b,t,v,l,p,e,j,(same _ _ _ _ (j.1.trans j.2.1.symm)).mpr h⟩

theorem endpoint (N : ℕ → ℕ) (k B : ℕ) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ c, Edge.Good c → found N c k B) ∧
    (Complexity.P ≠ Complexity.NP ↔ ∀ c, Edge.Good c → found N c k B) ∧
    (Complexity.P = Complexity.NP ↔ ∃ c, Edge.Good c ∧ ¬found N c k B) := by
  simp_rw [visible]
  exact Edge.target k B

end
end KnotRoundTrip.Next.Universal.Hide
