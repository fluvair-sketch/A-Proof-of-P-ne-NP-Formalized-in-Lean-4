import CubeTruncate

/-! The retained elevator clauses really are part of the graph.
They allow coordinate truncation on the selected family. -/
namespace KnotRoundTrip.Next.Chambers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open NameSwap (panel body pivot_spec)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def zero : TotalAssignment := fun _ => false
def boardAt (s : Bool) (x : W) := body s (panel x) x

theorem shift (k m : ℕ) (a : TotalAssignment) :
    skip m (trim k a)=trim (k-m) (skip m a) := by
  funext i
  simp only [skip,trim,show i+m<k ↔ i<k-m by omega]

theorem column (z : W) (c : Clause) (h : c∈expand z) :
    ∃ j, ∀ l∈c, l.var=j := by
  have unit (j) (a b d : Bool) : ∀ l∈clause j a b d, l.var=j := by
    intro l t
    simp only [clause,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl <;> rfl
  rcases List.mem_append.mp h with t|t
  · simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;> exact ⟨_,unit _ _ _ _⟩
  obtain ⟨i,_,q⟩ := List.mem_flatMap.mp t
  simp only [block,row,guards,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with (rfl|rfl)|rfl <;> exact ⟨_,unit _ _ _ _⟩

theorem panel_down {x : W} {a : TotalAssignment}
    (p : CNF.evalTotal a (expand (panel x))=true) : down (expand (panel x)) a := by
  have z : CNF.evalTotal zero (expand (panel x))=true := NameSwap.blank x
  intro k
  rw [CNF.evalTotal,List.all_eq_true] at p z ⊢
  intro c h
  obtain ⟨j,b⟩ := column _ _ h
  by_cases e : j<k
  · refine Eq.trans ?_ (p c h)
    exact Clause.evalTotal_eq_of_agree_internal _ fun l m =>
      ite_eq_left (show l.var<k by rw [b l m];exact e)
  refine Eq.trans ?_ (z c h)
  exact Clause.evalTotal_eq_of_agree_internal _ fun l m =>
    ite_eq_right (show ¬l.var<k by rw [b l m];exact e)

theorem blank (s : Bool) (x : W) : CNF.evalTotal zero (boardAt s x)=true := by
  rw [boardAt,NameSwap.evaluated]
  exact ⟨by cases s <;> exact ⟨rfl,rfl⟩,(pivot_spec x).2.2,NameSwap.blank x⟩

theorem retract {s : Bool} {x : W} {a : TotalAssignment}
    (p : CNF.evalTotal a (boardAt s x)=true) (h : a 2=false) : down (boardAt s x) a := by
  obtain ⟨⟨c,d⟩,t,v⟩ := (NameSwap.evaluated s (panel x) x a).mp p
  have u : a 0=false ∧ a 1=false := by
    cases s
    · exact ⟨c,d.trans h⟩
    exact ⟨d.trans h,c⟩
  intro k
  rw [boardAt,NameSwap.evaluated,shift,shift]
  refine ⟨?_,pivot_down x (a:=skip 2 a) h t _,panel_down v _⟩
  have low (i) (g : a i=false) : trim k a i=false := by simp [trim,g]
  cases s <;> simp [NameSwap.tap,low _ u.1,low _ u.2,low _ h]

theorem other (s : Bool) (x : W) :
    (∃ a : TotalAssignment, CNF.evalTotal a (boardAt s x)=true ∧ a 2=true) ↔ x∈SAT.language := by
  constructor
  · rintro ⟨a,h,t⟩
    exact (NameSwap.wired x).mp ⟨skip 2 a,((NameSwap.evaluated _ _ _ _).mp h).2.1,t⟩
  intro e
  obtain ⟨β,b,c⟩ := (NameSwap.wired x).mpr e
  have q : 2<NameSwap.off x := by unfold NameSwap.off;omega
  refine ⟨NameSwap.glue s x β zero,(NameSwap.join _ _ _ _ _).mpr ⟨b,NameSwap.blank _⟩,?_⟩
  simp [NameSwap.glue,c,q]

end
end KnotRoundTrip.Next.Chambers
