import LIndex
import KnotTime
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Topology.Instances.Discrete

/-! Product topology on answers, distinct from isotopy of a link.
Even a common linear deadline on a zero-work-tape *table* approximates
every reliable gate. The finite control is allowed to grow with the
horizon, but each individual machine is uniform on all its inputs. -/
namespace KnotRoundTrip.Next.FiberSpace
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Public Built)
open Register (Gate)
open Plain (sound)
open Filter Topology
open TM.FinsetDomain
open scoped Classical
noncomputable section

variable {g : W → W} {D : Gate} {k : ℕ}

def reliable (g : W → W) : Set Gate := {D | ∀ x, sound x (g x) (D x)}
def fast (g : W → W) : Set Gate := {D | Public D ∧ D∈reliable g}
def box (k : ℕ) := keySet k (fun _ => True)
def decisions (D : Gate) (k : ℕ) := (box k ×ˢ box k).filter fun t => D t.1 t.2=false
def table (D : Gate) (k : ℕ) := Jones.Laurent.Table.lookup (decisions D k)
def inputs (D : Gate) (k : ℕ) :=
  (decisions D k).image (fun p => pair p.1 p.2)

theorem member {x a : W} :
    (x,a)∈decisions D k ↔ (x.length ≤ k ∧ a.length ≤ k) ∧ D x a=false := by
  simp [decisions,box,mem_keySet]

theorem here {x a : W} (h : x.length ≤ k) (e : a.length ≤ k) :
    table D k x a=D x a := by
  apply Bool.eq_iff_iff.mpr
  rw [table,Jones.Laurent.Table.lookup,decide_eq_true_iff,member]
  cases D x a <;> simp [h,e]

theorem legal (s : D∈reliable g) (k : ℕ) : table D k∈fast g := by
  refine ⟨Jones.Laurent.Table.publicLookup _,fun x a m no => ?_⟩
  have t : (x,a)∈decisions D k := not_not.mp (of_decide_eq_false no)
  exact s x a m (member.mp t).2

/-- One-symbol positive answer, empty negative answer. The public
convention is d=false for a positive continuation. -/
def report (D : Gate) (x a : W) : W := if D x a then [] else [true]
def linearly (D : Gate) := ∃ M : TM 0, ∀ x a, ∀ t : ℕ,
  M.ProducesInTime (pair x a) (report D x a) t ↔
    (pair x a).length+(report D x a).length+3≤t

theorem physical (D : Gate) (k : ℕ) : linearly (table D k) := by
  let f : W → W := fun _ => [true]
  refine ⟨lookupTM f (inputs D k),fun x a => ?_⟩
  have e : pair x a ∈ inputs D k ↔ (x,a)∈decisions D k := by
    constructor
    · intro m
      obtain ⟨⟨y,b⟩,v,r⟩ := Finset.mem_image.mp m
      obtain ⟨rfl,rfl⟩ := pair_inj r
      exact v
    exact fun u => Finset.mem_image.mpr ⟨(x,a),u,rfl⟩
  have r : report (table D k) x a=KnotRoundTrip.Time.cut f (inputs D k) (pair x a) := by
    by_cases v : (x,a)∈decisions D k <;>
      simp [report,table,Jones.Laurent.Table.lookup,KnotRoundTrip.Time.cut,e,v,f]
  rw [r]
  exact KnotRoundTrip.Time.physical _ _ _

theorem converges (D : Gate) : Tendsto (table D) atTop (𝓝 D) := by
  refine tendsto_pi_nhds.mpr (fun x => tendsto_pi_nhds.mpr fun a => ?_)
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop (x.length+a.length)).mono
    fun n hn => (here (D:=D) (x:=x) (a:=a) (k:=n) (by omega) (by omega)).symm

theorem closed (g : W → W) : IsClosed (reliable g) := by
  have e : reliable g=⋂ (x : W) (a : W),
      if a∈Thread.ports x ∧ ¬Stars.live (g x) a then {D : Gate | D x a=true} else Set.univ := by
    ext D
    simp only [reliable,Set.mem_ofPred_eq,Set.mem_iInter,sound]
    constructor
    · intro s x a
      split
      · rename_i t
        exact Bool.eq_true_of_not_eq_false fun v => t.2 (s x a t.1 v)
      trivial
    intro s x a m v
    by_contra n
    have t := s x a
    rw [ite_eq_left ⟨m,n⟩] at t
    exact Bool.false_ne_true (v.symm.trans t)
  rw [e]
  refine isClosed_iInter fun x => isClosed_iInter fun a => ?_
  split
  · exact isClosed_eq (continuous_apply_apply x a) continuous_const
  exact isClosed_univ

theorem density (g : W → W) :
    closure (fast g ∩ {D | linearly D})=reliable g ∧ closure (fast g)=reliable g := by
  have sub : fast g⊆reliable g := fun _ h => h.2
  have p : closure (fast g ∩ {D | linearly D})=reliable g := by
    refine Set.Subset.antisymm
      (closure_minimal (Set.inter_subset_left.trans sub) (closed g)) (fun D s => ?_)
    exact mem_closure_of_tendsto (converges D)
      (Eventually.of_forall fun k => ⟨legal s k,physical D k⟩)
  exact ⟨p,Set.Subset.antisymm (closure_minimal sub (closed g))
    (p.ge.trans (closure_mono Set.inter_subset_left))⟩

theorem cannot {A : Set Gate} (b : ∀ x, Built x (g x)) (c : IsClosed A)
    (contains : ∀ d∈fast g, linearly d → d∈A) : Register.ideal∈A := by
  have sub : fast g ∩ {d | linearly d} ⊆ A := fun d e => contains d e.1 e.2
  have h := closure_minimal sub c
  rw [(density g).1] at h
  exact h (show Register.ideal∈reliable g from fun x => (Register.exhaustive (b x)).1)

end
end KnotRoundTrip.Next.FiberSpace
