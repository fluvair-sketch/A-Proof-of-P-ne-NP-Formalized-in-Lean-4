import LiftAdapt

/-!
Only a single Boolean output is needed for the global question.
On all sufficiently large realized panels it must be nonconstant
on SOME length-three path, with no obligation to identify which
edge, which room, a witness, or even the correct colour.
-/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests SecondExchange CheckedMenu
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

abbrev Selector := Query → Panel 5
def words : ℕ → Finset W
  | 0 => {[]}
  | n+1 => insert [] (((words n).image (List.cons false)) ∪ ((words n).image (List.cons true)))
theorem covered (n : ℕ) (w : W) (h : w.length≤n) : w∈words n := by
  induction n generalizing w with
  | zero => rw [List.length_eq_zero_iff.mp (by omega : w.length=0)];simp [words]
  | succ n ih =>
    cases w with
    | nil => exact Finset.mem_insert_self _ _
    | cons b w =>
      have p := ih w (by simpa using h)
      apply Finset.mem_insert_of_mem
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,p,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,p,rfl⟩)

def trial (w : W) : Program := ⟨fun _ => w,constFn_mem_FP w⟩
theorem above {x : W} {N : ℕ} (yesAt : yes (root x))
    (h : miss ((words N).image trial) (root x)) : N≤x.length := by
  by_contra! lt
  obtain ⟨w,t,p⟩ := yesAt
  have len : w.length≤x.length+1 := SAT.ThreeSAT.witness_length_le _ _ t
  exact h (trial w) (Finset.mem_image.mpr ⟨_,covered N w (by omega),rfl⟩) ⟨t,p⟩

def boardWord (A : Selector) (x : W) := publicWord x (A (root x))
def posts (F : ℕ → SAT.CNF) (A : Selector) (x : W) := plan F (root x) (A (root x))
def input (F : ℕ → SAT.CNF) (A : Selector) (x : W) (w : World) :=
  supplied F (boardWord A x w)
def valid (A : Selector) (x : W) := Realizes (root x) (A (root x))

theorem live {F : ℕ → SAT.CNF} (r : Building F) {A : Selector} {x : W}
    (p : valid A x) (w : World) : Forced (posts F A x w orientation) w.2 :=
  orientation_live r (promised p w)

variable {F : ℕ → SAT.CNF} {A : Selector} (r : Building F) (t : Weaves A)
include r t

theorem tension {Y : Type} [Fintype Y] {c : W → Y} (p : quick c)
    (k N : ℕ) (S : Finset Program) :
    ∃ g : Program, ∀ x, yes (root x) → ¬good g (root x) →
      N≤x.length ∧ Common F k x (A (root x)) ∧ miss S (root x) ∧
      dark S (root x) (A (root x)) ∧ ∀ u v, c (input F A x u)=c (input F A x v) := by
  have h : quick (fun z => c (supplied F z)) := fun a => (p a).comp (r.fast orientation)
  obtain ⟨j,a⟩ := absorb h
  obtain ⟨g,ok⟩ := transfer r t (max k j) (S ∪ (words N).image trial)
  refine ⟨g,fun x yesAt fail => ?_⟩
  obtain ⟨s,neg,sh⟩ := ok x yesAt fail
  have drop {z y : W} {d : ℕ} (le : d ≤ max k j)
      (eq : signature (max k j) z = signature (max k j) y) :
      signature d z=signature d y := by
    obtain ⟨f,hf⟩ := PNP.TriangleSimulation.signature_refines le
    exact (hf _).symm.trans ((congrArg f eq).trans (hf _))
  have lo : k ≤ max k j := le_max_left _ _
  have jle : j ≤ max k j := le_max_right _ _
  refine ⟨above yesAt (fun f m => neg f (Finset.mem_union_right _ m)),
    ⟨s.sat,s.real,fun u v => drop lo (s.raw _ _),
      ⟨s.wrapped.truth,s.wrapped.geometry,?_⟩⟩,
    fun f m => neg f (Finset.mem_union_left _ m),
    fun u v f m => sh u v f (Finset.mem_union_left _ m),
    fun u v => a _ _ (drop jle (s.raw _ _))⟩
  intro u v d
  have e := s.wrapped.agreement u v d
  exact Prod.ext (LivePairs.lower lo (congrArg Prod.fst e))
    (funext fun i => LivePairs.lower lo (congrFun (congrArg Prod.snd e) i))

def Cutter (F : ℕ → SAT.CNF) (A : Selector) :=
  ∃ c : W → Bool, quick c ∧ ∃ N, ∀ x : W, N≤x.length → valid A x →
    ∃ w, ¬flatAt (fun v => c (input F A x v)) w

theorem extract_solver (cut : Cutter F A) :
    ∃ g : Program, ∀ x, yes (root x) → good g (root x) := by
  obtain ⟨c,q,N,separate⟩ := cut
  obtain ⟨g,p⟩ := tension r t q 0 N ∅
  refine ⟨g,fun x h => ?_⟩
  by_contra n
  obtain ⟨le,s,_,_,same⟩ := p x h n
  obtain ⟨w,breaks⟩ := separate x le s.real
  exact breaks ⟨same _ _,same _ _,same _ _⟩

theorem cut_iff : Cutter F A ↔ P=NP := by
  constructor
  · intro h
    obtain ⟨g,works⟩ := extract_solver r t h
    by_contra ne
    obtain ⟨x,y,no⟩ := failure ne g
    exact no (works x y)
  · intro eq
    obtain ⟨c,q,law⟩ := colour_of_eq eq
    refine ⟨c,q,0,fun x _ p => ⟨(0,false),?_⟩⟩
    have h (w) : c (input F A x w)=w.2 := law _ _ (live r p w)
    intro flat
    have a := flat.1
    exact Bool.false_ne_true ((h (0,false)).symm.trans (a.trans (h _)))

end
end Elevator
#print axioms Elevator.tension
#print axioms Elevator.extract_solver
#print axioms Elevator.cut_iff
