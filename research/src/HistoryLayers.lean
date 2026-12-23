import HistoryRivals

/-! A horizontal layer is specified by the number of rival inputs
still consistent with the transcript, not by an absolute time, a
particular slot, a sequence of controls, or a direction of travel. -/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {k : ℕ} (D : Tester) (u : Inside.Data k) (i : Fin (Inside.cuts k))

def leftCount (j : ℕ) := (pool D u i j).card
def layer (r j : ℕ) := j < D.time k u ∧ r < leftCount D u i j ∧ leftCount D u i (j+1)≤r

theorem monotone : Antitone (leftCount D u i) :=
  fun _ _ le => card_le_card (decrease D u i le)

theorem endpoints : leftCount D u i 0=2^(k^3) ∧ leftCount D u i (D.time k u)=1 := by
  rw [leftCount,start_pool,card_univ,Inside.population,leftCount,final_pool,card_singleton]
  exact ⟨rfl,rfl⟩

theorem cross (r : ℕ) (lo : 1≤r) (hi : r<2^(k^3)) : ∃! j, layer D u i r j := by
  obtain ⟨a,b⟩ := endpoints D u i
  have e : ∃ m, leftCount D u i m≤r := ⟨_,b.trans_le lo⟩
  let m := Nat.find e
  have small : leftCount D u i m≤r := Nat.find_spec e
  have bound : m≤D.time k u := Nat.find_min' e (b.trans_le lo)
  have pos : m≠0 := by intro eq;rw [eq,a] at small;omega
  let j := m-1
  have eq : m=j+1 := by unfold j;omega
  have h : r<leftCount D u i j := by
    by_contra! l
    have z : m≤j := Nat.find_min' e l
    omega
  refine ⟨j,⟨by omega,h,by rwa [← eq]⟩,?_⟩
  rintro q ⟨_,l,p⟩
  have low : m≤q+1 := Nat.find_min' e p
  have high : q<m := by
    by_contra! t
    exact (not_le.mpr l) ((monotone D u i t).trans small)
  omega

theorem charge {r j : ℕ} (e : layer D u i r j) : active D u i j := by
  let P := D.P k
  let x := P.start (Wall.input u u)
  have strict : (pool D u i (j+1)).card < (pool D u i j).card :=
    lt_of_le_of_lt e.2.2 e.2.1
  obtain ⟨v,inV,outV⟩ := exists_mem_notMem_of_card_lt_card strict
  have a := (inside _ _ _).mp inV
  have b := mt (inside _ _ _).mpr outV
  have add : trace D u i (j+1) = trace D u i j ++
      (if Tape.passes P (orbit P.next j x) (wall k i)
        then [(P.next (orbit P.next j x)).control] else []) := by
    change Tape.trail P _ (j+1) x = Tape.trail P _ j x ++ _
    rw [Horizontal.concat]
    simp only [Tape.trail,Tape.passes]
    split <;> simp_all
  have pass : Tape.passes P (orbit P.next j x) (wall k i) := by
    by_contra t
    rw [ite_eq_right t,List.append_nil] at add
    exact b (add.symm ▸ a)
  rw [ite_eq_left pass] at add
  have run := raw D u i (j+1) e.1
  rw [add] at run
  refine ⟨pass,(Horizontal.removes _ (Wall.sep (D.sound k) i) _ _ u run).mpr ?_⟩
  exact ⟨v,a,by rw [←add];exact b⟩

theorem witness {G : List Bool → List Bool} {σ : Circuit.Port → Circuit.Port}
    (g : Circuit.Compile G) (cycle : Circuit.cycle σ) {r j : ℕ} (e : layer D u i r j) :
    ∃ v : Inside.Data k, v∈pool D u i j ∧ v∉pool D u i (j+1) ∧ u≠v ∧
      Wall.input u u ∈ Circuit.fullTour G σ ∧ Wall.input u v ∈ Circuit.obstruction G σ ∧
      ∀ a : List Bool, a.length=2 → Circuit.splitAt G σ (Wall.input u v) a := by
  have pay : Wall.barrier (D.P k) (D.time k) u i
      (Horizontal.useful (history (D.P k) (D.time k) i) (trace D u i j)) j :=
    ⟨e.1,rfl,charge D u i e⟩
  obtain ⟨_,v,ne,inV,outV,yes,no,both⟩ := Wall.certificate g cycle (D.sound k) pay
  exact ⟨v,(inside _ _ _).mpr inV,fun h => outV ((inside _ _ _).mp h),ne,yes,no,
    fun a ha => (both a ha).2.2.2.1⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.cross
#print axioms Elevator.Volume.witness
