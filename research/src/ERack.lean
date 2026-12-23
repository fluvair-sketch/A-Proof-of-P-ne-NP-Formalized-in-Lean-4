import ERead
import EEmit
import EObserved

/-! An actual witness of the old, previously parameterized Rack
contract. Even a dead child restriction has the same footprint. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT LivePairs LiveFork EqualReturn SixPorts
open scoped Classical
noncomputable section
variable {p x : Bits} {a : Role} {b : Bool} {φ : CNF}

theorem nonterminal (h : Source x p φ) :
    ¬ ThreeSAT.Witness (paper x) (head a (limit x) p) := by
  intro ok
  have l := longer (readback h ok List.prefix_rfl).1
  rw [length] at l;omega

theorem kids (h : Source x p φ) (a : Role) (b : Bool) :
    yes (child (stage a (x,p)) b) ↔ permitted a b ∧ yes (child (x,p) b) := by
  constructor
  · rintro ⟨w,hw,e⟩
    change head a (limit x) p++[b] <+: w at e
    have base : head a (limit x) p <+: w := (List.prefix_append _ _).trans e
    obtain ⟨m,r⟩ := readback h hw base
    have u := m.mode
    have e' := (specify.mp e).2.2
    rw [length] at e'
    rw [e'] at r u
    exact ⟨u,r⟩
  rintro ⟨u,w,hw,e⟩
  exact ⟨_,extension h u hw e,kept _ _ _ _ _⟩

theorem port (h : Source x p φ) (b : Bool) :
    yes (stage (some b) (x,p)) ↔ yes (child (x,p) b) := by
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨m,g⟩ := readback h hw (show head (some b) (limit x) p <+: w from e)
    have hit : Assignment.get w (width (limit x))=b := by
      simpa [permitted,eq_comm] using m.mode
    rw [hit] at g;exact g
  rintro ⟨w,hw,e⟩
  refine ⟨_,extension h (a:=some b) (b:=b) (Or.inr rfl) hw e,?_⟩
  exact (List.prefix_append _ _).trans (kept _ _ _ _ _)

theorem literal (h : Source x p φ) (b : Bool) :
    yes (child (stage none (x,p)) b) ↔ yes (child (x,p) b) :=
  (kids h none b).trans (and_iff_right (Or.inl rfl))

theorem physical {u v : Query} (e : u.1=v.1) (a b : Role) :
    Physical (stage a u) (stage b v) := by
  unfold stage;rw [e]
  exact smooth (by rw [count,count]) _

def rack : Rack where
  stage := stage
  uniform := uniform
  fixed _ _ _ _ _ _ e := physical e
  fresh q _ h := by
    obtain ⟨_,src⟩ := has_source h
    exact nonterminal src
  answer q _ h := by
    obtain ⟨_,src⟩ := has_source h
    exact literal src
  mode q _ h b := by
    obtain ⟨_,src⟩ := has_source h
    exact (port src b).trans (literal src b).symm

theorem hidden {u v : Query} {b : Bool} (e : u.1=v.1) (f : Forced u b) (c d : Role) :
    exposed 2 (stage c u)=exposed 2 (stage d v) := by
  obtain ⟨_,h⟩ := has_source f
  unfold stage head;rw [←e]
  exact visible (alignment h.code) (by rw [count,count])

theorem paired (u v : Query) (e : u.1=v.1) (f : Forced u false) (g : Forced v true) :
    PairAt (asScreen rack) 2 :=
  ⟨u,v,e,f,g,physical e _ _,hidden e f _ _⟩

theorem criterion : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ k, PairAt (asScreen rack) k := pair_iff (asScreen rack)

theorem complete : PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ k, FlatEndpoint.Clash rack k := FlatEndpoint.exact rack

end
end KnotRoundTrip.Next.Ports
