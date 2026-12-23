import VolumeBarrier
import RunSpaceEndpoint

/-! The moving cut and its runner-up are local to the actual history.
One sequence of positive public inputs precedes the quantifier over
all deciders. The last cut and the eliminated rival precede the choice
of an expansion and any cyclic port order. The lower bound holds at
the crossing, not just at eventual halting. -/
namespace Elevator.Volume
open Complexity Finset KnotRoundTrip.Next Wall Elevator.History
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {n k r j : ℕ} {M : TM n} {D : Tester} {u : Inside.Data k}

def Contrary (u v : Inside.Data k) :=
  u≠v ∧ (Wall.input u u).length=(Wall.input u v).length ∧
    ∀ G, Circuit.Compile G → ∀ σ, Circuit.cycle σ →
    Wall.input u u∈Circuit.fullTour G σ ∧ Wall.input u v∈Circuit.obstruction G σ ∧
    ∀ a : List Bool, a.length=2 →
      Static.valid (Wall.input u v) a ∧ Static.value (Static.base (Wall.input u u)) a=1 ∧
      Static.value (Static.base (Wall.input u v)) a=0 ∧
      Circuit.splitAt G σ (Wall.input u v) a

theorem contrary {v : Inside.Data k} (ne : u≠v) : Contrary u v := by
  refine ⟨ne,(Wall.dimension u u).trans (Wall.dimension u v).symm,fun G g σ c => ?_⟩
  have no : Wall.input u v∉Circuit.closed := mt (Wall.language _ _).mp ne
  refine ⟨by rw [Circuit.tour_eq g c,Wall.language],by rw [Circuit.opposite_problem g c];exact no,?_⟩
  intro a len
  have l := (Wall.valid_iff u v a).mpr len
  exact ⟨l,(Wall.value u u a len).trans (ite_eq_left rfl),
    (Wall.value u v a len).trans (ite_eq_right ne), (Circuit.local_split g c l).mpr
      (fun p => no ⟨a,p⟩)⟩

theorem removed {i : Fin (Inside.cuts k)} (atCut : layer D u i r j) :
    ∃ v, v∈pool D u i j ∧ v∉pool D u i (j+1) ∧ Contrary u v := by
  have strict : (pool D u i (j+1)).card < (pool D u i j).card :=
    lt_of_le_of_lt atCut.2.2 atCut.2.1
  obtain ⟨v,yes,no⟩ := exists_mem_notMem_of_card_lt_card strict
  exact ⟨v,yes,no,contrary fun eq => no (eq ▸ member D u i _ atCut.1)⟩

def AtStep (M : TM n) (D : Tester) (u : Inside.Data k) (r j : ℕ) :=
  reaches D u (2^r) j ∧
  (∃! i, lastAt D u (2^r) j i) ∧
  (∃ i, lastAt D u (2^r) j i ∧ active D u i j ∧
    ∃ v, v∈pool D u i j ∧ v∉pool D u i (j+1) ∧ Contrary u v) ∧
  ∀ s, Profile M (Wall.input u u) (D.time k u) s →
    Inside.cuts k*(target k+1-r) ≤ spent D u s (j+1) ∧
    spent D u s (j+1) ≤ (Multiple.constant M+1)*∑ l ∈ range (j+1), (s l+1)

def AllLayers (M : TM n) (D : Tester) (u : Inside.Data k) :=
  (∀ t, Horizontal.stopped M (Wall.input u u) t ↔ t=D.time k u) ∧
  (∀ s, Profile M (Wall.input u u) (D.time k u) s →
    ∀ i t, t≤D.time k u → 2^target k < leftCount D u i t * 2^due D u i s t) ∧
  ∀ r, r<k^3 → ∃! j, AtStep M D u r j

theorem derive {T : ℕ → ℕ} (h : M.DecidesInTime Circuit.closed T)
    (always : Always (canonical (indexFor h)) u) (pos : 0<k) :
    AllLayers M (canonical (indexFor h)) u := by
  let B := canonical (indexFor h)
  have timing (t) : Horizontal.stopped M (Wall.input u u) t ↔ t=B.time k u := by
    have sameTime {q} (a : Horizontal.stopped M (Wall.input u u) q) : q=B.time k u :=
      (B.physical k u _).mp (unchanged_time a)
    obtain ⟨c,t0,_,go,halt,_⟩ := h (Wall.input u u)
    have real : Horizontal.stopped M (Wall.input u u) t0 := ⟨c,go,halt⟩
    exact ⟨sameTime,fun e => by rw [e,←sameTime real];exact real⟩
  have lift {s} (a : Profile M (Wall.input u u) (B.time k u) s) :
      Profile B.tm (Wall.input u u) (B.time k u) s :=
    unchanged_space ((timing _).mpr rfl) a
  refine ⟨timing,fun _ p i _ le => conservation B u i always (lift p) le,?_⟩
  intro r bound
  obtain ⟨j,whereAt,unique⟩ := horizon B u pos (2^r) (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) bound)
  have one := last_one B u whereAt
  obtain ⟨i,final⟩ := one.exists
  refine ⟨j,⟨whereAt,one,⟨i,final,charge B u i final.1,removed final.1⟩,?_⟩,fun l e => unique l e.1⟩
  intro s p
  have b := prefix_bound B u always (lift p) whereAt
  have coef : Multiple.constant B.tm=Multiple.constant M := unchanged_constant M
  rw [coef] at b
  exact b

/-- One common input sequence. Each fixed solver has its own onset K.
The statement is existential; there is no hard input generator. -/
theorem horizontal :
    ∃ x : ∀ k, Inside.Data k, (∀ k, Wall.input (x k) (x k)∈Circuit.closed) ∧
      ∀ n (M : TM n), Correct M Circuit.closed →
      ∃ (T : ℕ → ℕ) (h : M.DecidesInTime Circuit.closed T) (K : ℕ),
      ∀ k≥K, AllLayers M (canonical (indexFor h)) (x k) ∧ Required M (x k) := by
  obtain ⟨x,a⟩ := all_machines
  refine ⟨x,fun k => (Wall.language _ _).mpr rfl,fun n M ok => ?_⟩
  obtain ⟨_,h⟩ := clock ok
  obtain ⟨K,b⟩ := a (indexFor h)
  refine ⟨_,h,K,fun k big => ?_⟩
  obtain ⟨six,always⟩ := b k big
  exact ⟨derive h always (by omega),History.transfer h (long _ _ six always) (by omega)⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.contrary
#print axioms Elevator.Volume.horizontal
