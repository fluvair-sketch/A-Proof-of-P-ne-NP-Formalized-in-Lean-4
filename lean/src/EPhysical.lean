import SSites
import EClimb

/-! A genuine adjacent edge produces a pair of closed computations
on one crossing projection. The decision bit is *read* from the
unmarked colour count, not used to place or remove a crossing. -/
namespace KnotRoundTrip.Next.Edge
open Complexity
open PNP.TriangleSimulation (Probe radius)
open Universal.Switch (twoSites diagram trial)
open scoped Classical
noncomputable section

def pattern (c : Probe) (x a : W) (b : Bool) :=
  let u := word x a
  let v := word x (a++[b])
  let r := radius c.degree u
  a.length≤x.length ∧ same_clock c x a b ∧
    twoSites (diagram c r u v false) (diagram c r u v true) ∧
    (trial c r u v false:Universal.Small.F)=6 ∧
    (trial c r u v true:Universal.Small.F)=1

theorem physical (c : Probe) (x a : W) (b : Bool) :
    pattern c x a b ↔ a.length≤x.length ∧ change c x a b := by
  by_cases h : a.length≤x.length
  · have eq := even c h b
    have two := Universal.Switch.paired c (word x a) (word x (a++[b])) (eq.1.trans eq.2.1.symm)
    simp only [pattern,change,two.2.1,two.2.2,two.1,eq,h,true_and]
  exact iff_of_false (fun e => h e.1) (fun e => h e.1)

def Event (c : Probe) (k B : ℕ) :=
  ∃ x w a b t, SAT.ThreeSAT.Witness x w ∧ B≤x.length ∧ w.length^k≤x.length ∧
    w=a++b::t ∧ pattern c x a b

theorem event (p : Finset Probe) {k B : ℕ} (h : Jump p k B) (c : Probe) (m : c∈p) :
    Event c k B := by
  obtain ⟨x,w,l,v,t,e,_⟩ := h
  obtain ⟨a,b,r,u,n,_⟩ := e c m
  have width := SAT.ThreeSAT.witness_length_le _ _ v
  rw [u,List.length_append,List.length_cons] at width
  exact ⟨x,w,a,b,r,v,l,t,u,(physical _ _ _ _).mpr ⟨by omega,n⟩⟩

theorem target (k B : ℕ) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∀ c, Good c → Event c k B) ∧
    (P≠NP ↔ ∀ c, Good c → Event c k B) ∧
    (P=NP ↔ ∃ c, Good c ∧ ¬Event c k B) := by
  have a : P≠NP ↔ ∀ c, Good c → Event c k B := by
    constructor
    · intro z c h
      exact event {c} (menu z _ (Finset.singleton_nonempty c) (by simpa using h) k B)
        _ (Finset.mem_singleton_self _)
    intro t;apply obstruction.1.mpr
    intro c h
    obtain ⟨x,w,p,b,r,_,_,_,_,ev⟩ := t c h
    exact ⟨x,p,b,((physical _ _ _ _).mp ev).2⟩
  refine ⟨BarrierRoundTrip.Positive.Lap.r1_strength.trans a,a,?_⟩
  constructor
  · intro eq
    obtain ⟨c,g,y⟩ := stationary eq
    refine ⟨c,g,?_⟩
    rintro ⟨x,w,p,b,t,_,_,_,_,h⟩
    exact y _ _ _ ((physical _ _ _ _).mp h).2
  rintro ⟨c,g,n⟩
  exact Classical.byContradiction fun z => n (a.mp z c g)

end
end KnotRoundTrip.Next.Edge
