import FibreUniversal

/-! Select any existing positive assignment to orient the
variables. Move a positive literal to the last position of each
clause. This makes one uniform all-ones certificate valid through
the actual split, without changing the original solution type. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def orient (a : TotalAssignment) (x : Lit) : Lit :=
  ⟨a x.var == x.sign,x.var⟩
def order : Clause → Clause
  | [x,y,w] => if w.sign then [x,y,w] else if y.sign then [x,w,y] else [w,y,x]
  | c => c
def change (a : TotalAssignment) (c : Clause) := order (c.map (orient a))
def prepare (a : TotalAssignment) (φ : CNF) : CNF := φ.map (change a)
def last (φ : CNF) := ∀ c∈φ, ∃ x y w, c=[x,y,w] ∧ w.sign=true
def flip (a u : TotalAssignment) : TotalAssignment :=
  fun i => if a i then u i else !u i

theorem last_three (h : last φ) : φ.Is3CNF := by
  intro c k
  obtain ⟨_,_,_,rfl,_⟩ := h _ k
  rfl
theorem retained_last (h : last φ) : last (clean φ) :=
  fun _ t => h _ (List.mem_filter.mp t).1
theorem placed_last (h : φ.Is3CNF) (k : CNF.evalTotal a φ=true) : last (prepare a φ) := by
  intro c t
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp t
  have u := List.all_eq_true.mp k s e
  obtain ⟨x,y,w,rfl⟩ := List.length_eq_three.mp (h s e)
  simp only [Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,
    Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false] at u
  simp only [change,List.map_cons,List.map_nil,order]
  split
  · next e => exact ⟨_,_,_,rfl,e⟩
  split
  · next e => exact ⟨_,_,_,rfl,e⟩
  next v t =>
    exact ⟨_,_,_,rfl,by simp [orient] at v t ⊢;grind⟩

theorem stable_order (c : Clause) (u : TotalAssignment) :
    Clause.evalTotal u (order c)=Clause.evalTotal u c := by
  unfold order;split
  · split
    · rfl
    split <;> simp [Clause.evalTotal,Bool.or_assoc,Bool.or_comm]
  rfl
theorem changed_lit (a u : TotalAssignment) (x : Lit) :
    Lit.evalTotal u (orient a x)=Lit.evalTotal (flip a u) x := by
  simp only [Lit.evalTotal,orient,flip]
  cases a x.var <;> cases u x.var <;> cases x.sign <;> rfl
theorem changed_formula (a u : TotalAssignment) (φ : CNF) :
    CNF.evalTotal u (prepare a φ)=CNF.evalTotal (flip a u) φ := by
  simp only [prepare,CNF.evalTotal,List.all_map,Function.comp_def,change,stable_order]
  simp only [Clause.evalTotal,List.any_map,Function.comp_def,changed_lit]
  rfl

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
