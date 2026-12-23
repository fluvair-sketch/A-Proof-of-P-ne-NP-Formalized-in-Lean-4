import PanelSignal

/-! The second observation fixes only the selector bits, the side and bit 6. No vertex is deleted. Every vertex of the enclosing cube must be a real solution. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
abbrev Space (n m : ℕ) := Port n m → ℝ
def color (s : Bool) : ℝ := if s then 1 else 0
def interval (p : Space n m) := ∀ k, 0≤p k ∧ p k≤1
def corner (p : Space n m) (a : State n m) := ∀ k, (p k=0 → a k=false) ∧ (p k=1 → a k=true)
def fixedAt (L : Layout n m) (e : Test n) (s : Bool) (p : Space n m) :=
  p (bit 0)=color s ∧ p (bit 6)=1 ∧
  (∀ j i, p (row j i)=color (decide ((L (atLane e j)).1=i))) ∧
  (∀ j i, p (col j i)=color (decide ((L (atLane e j)).2=i)))
def body (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) : Set (Space n m) :=
  {p | interval p ∧ fixedAt L e s p ∧
    ∀ a, corner p a → CNF.evalTotal (push a) (formula L H)=true}

def arrow (p : Space n m) (i j : Port n m) := p i≠0 → p j=1
def high (p : Space n m) : State n m := fun i => decide (p i≠0)
def low (p : Space n m) : State n m := fun i => decide (p i=1)
def atLow (p : Space n m) (j : Port n m) : State n m :=
  fun k => if k=j then low p k else high p k

variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p : Space n m} {a : State n m} {u v : Port n m}
theorem upper (p : Space n m) : corner p (high p) := by
  intro i;constructor <;> intro h <;> simp [high,h]
theorem lower (p : Space n m) : corner p (low p) := by
  intro i;constructor <;> intro h <;> simp [low,h]
theorem replace (p : Space n m) (j : Port n m) : corner p (atLow p j) := by
  intro i
  unfold atLow
  split
  · exact lower p i
  exact upper p i
theorem induced (all : ∀ a, corner p a → a u=true → a v=true)
    (d : u≠v) : arrow p u v := by
  intro h
  have t := all _ (replace p v) (by simp [atLow,high,d,h])
  simpa [atLow,low] using t
theorem nonzero (k : corner p a) (h : a u=true) : p u≠0 := by
  intro v
  exact Bool.false_ne_true (((k _).1 v).symm.trans h)
theorem consequence (k : corner p a) (g : arrow p u v) (h : a u=true) : a v=true :=
  (k _).2 (g (nonzero k h))

def links (L : Layout n m) (e : Test n) (s : Bool) (p : Space n m) :=
  (∀ j, arrow p (flag j) (arm j)) ∧
  (s=true → arrow p (bit 5) (bit 7)) ∧
  (∀ j, arrow p (feed j) (via j (L (atLane e j)).1)) ∧
  ∀ j i, (L (atLane e j)).2=(L i).2 → arrow p (via j (L i).1) (data i)
def negative (H : Sheet n) (p : Space n m) :=
  (p (bit 2)≠0 → p (bit 3)=0) ∧
  (p (bit 2)≠0 → p (bit 4)=0) ∧
  ∀ f, H f=true → (∀ j, p (data (atLane f j))≠0) → False
def raised (p : Space n m) := ∃ j, p (flag j)=1
theorem front (h : fixedAt L e s p) (k : corner p a) :
    a (bit 0)=s ∧ a (bit 6)=true ∧ selection L e a := by
  have r (w : Port n m) (b : Bool) (v : p w=color b) : a w=b := by
    cases b
    · exact (k w).1 v
    · exact (k w).2 v
  exact ⟨r _ _ h.1,(k _).2 h.2.1,fun j i => r _ _ (h.2.2.1 j i),
    fun j i => r _ _ (h.2.2.2 j i)⟩

theorem inspect (w : p∈body L H e s) :
    links L e s p ∧ negative H p ∧ raised p := by
  have g : ∀ a, corner p a → fits L H a := fun a k => (material _ _ _).mp (w.2.2 a k)
  have U := g _ (upper p)
  have D := g _ (lower p)
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro j
    refine induced (fun a k => (g a k).2.1 j (front w.2.1 k).2.1) ?_
    fin_cases j <;> simp [flag,arm,bit]
  · intro t
    exact induced (fun a k => (g a k).1.2.2.1 ((front w.2.1 k).1.trans t)) (by simp [bit])
  · intro j
    refine induced (fun a k => (g a k).2.2.1 j _
      (((front w.2.1 k).2.2.1 j _).trans (decide_eq_true rfl))) ?_
    simp [feed,bit,via,bank]
  · intro j i r
    refine induced (fun a k b => (g a k).2.2.2.1 j i b
      (((front w.2.1 k).2.2.2 j _).trans (decide_eq_true r))) ?_
    simp [via,bank,data]
  · simpa [high] using U.1.1
  · simpa [high] using U.1.2.1
  · intro f h u
    exact U.2.2.2.2 f h (fun j => decide_eq_true (u j))
  rcases D.1.2.2.2 with t|t|t
  · exact ⟨0,of_decide_eq_true t⟩
  · exact ⟨1,of_decide_eq_true t⟩
  · exact ⟨2,of_decide_eq_true t⟩

theorem sufficient (h : interval p) (f : fixedAt L e s p) (w : links L e s p)
    (b : negative H p) (r : raised p) : p∈body L H e s := by
  refine ⟨h,f,fun a k => (material _ _ _).mpr ?_⟩
  obtain ⟨l,t,R,C⟩ := front f k
  refine ⟨⟨fun g => (k _).1 (b.1 (nonzero k g)),fun g => (k _).1 (b.2.1 (nonzero k g)),
    fun v => consequence k (w.2.1 (l.symm.trans v)),?_⟩,fun j _ => consequence k (w.1 j),?_,?_,?_⟩
  · obtain ⟨j,v⟩ := r
    have y := (k _).2 v
    fin_cases j
    · exact .inl y
    · exact .inr (.inl y)
    · exact .inr (.inr y)
  · intro j i u
    have d := of_decide_eq_true ((R j i).symm.trans u)
    rw [← d]
    exact consequence k (w.2.2.1 j)
  · intro j i u v
    exact consequence k (w.2.2.2 j i (of_decide_eq_true ((C j _).symm.trans v))) u
  intro z g u
  exact b.2.2 _ g fun j => nonzero k (u j)

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
