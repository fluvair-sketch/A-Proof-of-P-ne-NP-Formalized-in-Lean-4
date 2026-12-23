import PanelRestrict
import TandemBoards

/-! Binary support includes every raw position, the unused coordinates and the repeated-index tests. No challenge or hidden coordinate is appended to the public middle word. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

variable {L : Layout n m} {H G : Sheet n}

def represented (n m i : ℕ) := ∃ w : Port n m, coord w=i
def key (n m i : ℕ) : Port n m :=
  if h : represented n m i then Classical.choose h else bit 0
def update (a : TotalAssignment) (b : State n m) (i : ℕ) :=
  if represented n m i then push b i else a i
theorem fetch (a : TotalAssignment) (b : State n m) : pull (update a b)=b := by
  funext i
  change update a b (coord i)=b i
  rw [update,ite_eq_left (show represented n m (coord i) from ⟨i,rfl⟩)]
  exact congrFun (section_eq b) _
theorem unchanged {a : TotalAssignment} {b : State n m} {i : ℕ}
    (h : b (key n m i)=pull a (key n m i)) : update a b i=a i := by
  by_cases t : represented n m i
  · have e : coord (key n m i)=i := by rw [key,dite_eq_left t]; exact Classical.choose_spec t
    exact (congrArg (update a b) e.symm).trans
      ((congrFun (fetch a b) _).trans (h.trans (congrArg a e)))
  simp [update,t]

theorem keep (L : Layout n m) (H G : Sheet n) (i j : ℕ)
    {a : TotalAssignment} (p : CNF.evalTotal a (formula L H)=true) :
    ∃ b, CNF.evalTotal b (formula L G)=true ∧ b i=a i ∧ b j=a j := by
  let u := prune L (key n m i) (key n m j) (pull a)
  have q : fits L G u := transfer G ((actual L H a).mp p)
  exact ⟨update a u,(actual _ _ _).mpr (by rw [fetch]; exact q),
    unchanged (protected_mark (.inl rfl)),unchanged (protected_mark (.inr rfl))⟩

theorem binary (L : Layout n m) (H G : Sheet n) (i j : ℕ) (b c : Bool) :
    Tandem.pairView (formula L H) i j b c ↔ Tandem.pairView (formula L G) i j b c := by
  constructor
  · rintro ⟨a,h,rfl,rfl⟩;exact keep L H G i j h
  · rintro ⟨a,h,rfl,rfl⟩;exact keep L G H i j h

theorem same_middle (L : Layout n m) (H G : Sheet n) :
    Overall.compress (formula L H).encode = Overall.compress (formula L G).encode := by
  apply Overall.factors
  intro i b
  rw [Overall.semantic (typed _ _),Overall.semantic (typed _ _)]
  simpa only [Tandem.pairView,and_self] using binary L H G i i b b

end
end KnotRoundTrip.Next.Shore.Panel
