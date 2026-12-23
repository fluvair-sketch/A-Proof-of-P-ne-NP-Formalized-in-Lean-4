import ExpoTruth
import SparseBundle
import Complexitylib.Classes.P.Verdict

/-! Arbitrary finitely many P tests, and arbitrary interpretation
even depending on the common suffix. A finite list of fixed-width
prefixes suffices for ALL suffixes, not only infinitely many lengths.
The counterexamples have a bounded Hamming distance. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
open Sparse (reads emits)
variable {J : Type} [Fintype J] (d : J → Language)
def view (d : J → Language) (x : W) (j : J) := decide (x∈d j)
abbrev Table (J : Type) := (J → Bool) → Bool

theorem record (p : ∀ j, d j∈P) (a : J → Bool) :
    reads id (fun x => view d x=a) := by
  have one (j) : reads id (fun x => view d x j=a j) := by
    have u : FPPred (fun x => x∈d j) := exists_decisionFn_of_mem_P (p j)
    cases z : a j
    · exact ⟨_,u.not,fun _ => by simp [view]⟩
    exact ⟨_,u,fun _ => by simp [view]⟩
  exact (Sparse.every (p:=fun j x => view d x j=a j) one).iff fun _ => funext_iff.symm

def readout (d : J → Language) (A : Table J) : Language := {x | A (view d x)=true}

theorem quick (p : ∀ j, d j∈P) (A : Table J) : readout d A∈P := by
  have h : emits id (fun x => [A (view d x)]) :=
    Sparse.switch (record d p) (g:=fun i _ => [A i]) (fun i => emits.const _ _)
  exact FPPred.mem_P (FPPred.of_flag (emits.fp id_mem_FP h))

theorem array (p : ∀ j, d j∈P) :
    ∃ n : ℕ, ∃ v : Table J → W, (∀ i, (v i).length=n) ∧
    ∀ i u, (v i++u∈hard ↔ i (view d (v i++u))=false) := by
  choose w h using fun i => against (quick d p i)
  let n := Finset.univ.sup (fun i => (w i).length)
  let v := fun i => w i++List.replicate (n-(w i).length) false
  have right (i) : (v i).length=n := by
    have m : (w i).length≤n := Finset.le_sup (f:=fun j => (w j).length) (Finset.mem_univ _)
    simp only [v,List.length_append,List.length_replicate];omega
  refine ⟨n,v,right,fun i u => ?_⟩
  simp only [v,List.append_assoc,h,readout,Set.mem_ofPred_eq,Bool.not_eq_true]

theorem clash (p : ∀ j, d j∈P) :
    ∃ n : ℕ, ∃ v : Table J → W, (∀ i, (v i).length=n) ∧
    ∀ u : W, ∃ i j, v i++u∈hard ∧ v j++u∉hard ∧
      view d (v i++u)=view d (v j++u) := by
  obtain ⟨n,v,l,k⟩ := array d p
  refine ⟨n,v,l,fun u => ?_⟩
  let pool := fun b => ∃ i, view d (v i++u)=b ∧ v i++u∈hard
  let t : Table J := fun b => decide (pool b)
  have a : t (view d (v t++u))=true ↔ pool (view d (v t++u)) := decide_eq_true_iff
  have b : v t++u∉hard := by
    intro m
    exact Bool.false_ne_true (((k t u).mp m).symm.trans (a.mpr ⟨t,rfl,m⟩))
  have c := mt (k t u).mpr b
  obtain ⟨i,e,m⟩ := a.mp (Bool.eq_true_of_not_eq_false c)
  exact ⟨i,t,m,b,e⟩

theorem same_suffix (p : ∀ j, d j∈P) :
    ∃ n : ℕ, ∀ u : W, ∃ a b : W, a.length=n ∧ b.length=n ∧ a≠b ∧
      a++u∈hard ∧ b++u∉hard ∧ ∀ j, (a++u∈d j ↔ b++u∈d j) := by
  obtain ⟨n,v,l,t⟩ := clash d p
  refine ⟨n,fun u => ?_⟩
  obtain ⟨i,j,e,g,a⟩ := t u
  exact ⟨v i,v j,l _,l _,fun h => g (h ▸ e),e,g,
    fun j => decide_eq_decide.mp (congrFun a j)⟩

end
end KnotRoundTrip.Next.Expo
