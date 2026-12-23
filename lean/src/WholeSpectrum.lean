import SquareGap

/-! One input string: an arbitrary exact 3-CNF, including syntactic
failure as an ordinary negative instance. Every output coordinate
is determined by the possible values of variables in full solutions.
Absent variables are free, so even the old input length is not a
field in the new input. The two orientations use the same test. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

open Chambers (width)
def supported (x : W) (i : ℕ) (b : Bool) :=
  ∃ w : W, ThreeSAT.Witness x w ∧ (i<x.length+1 → Assignment.get w i=b)
def same (x y : W) := ∀ i b, supported x i b ↔ supported y i b
def free (x : W) (j : ℕ) := ∀ i, j≤ i → ∀ b, supported x i b
def both (x : W) (i : ℕ) := supported x i false ∧ supported x i true
theorem solution (x : W) (i : ℕ) : (∃ b, supported x i b) ↔ x∈ThreeSAT.language := by
  rw [ThreeSAT.mem_language_iff_witness]
  exact ⟨fun ⟨_,w,h,_⟩ => ⟨_,h⟩,
    fun ⟨w,h⟩ => ⟨Assignment.get w i,w,h,fun _ => rfl⟩⟩

theorem semantic {φ : CNF} (h : φ.Is3CNF) (i : ℕ) (b : Bool) :
    supported φ.encode i b ↔ ∃ a : TotalAssignment, CNF.evalTotal a φ=true ∧ a i=b := by
  constructor
  · rintro ⟨w,t,f⟩
    have p : CNF.evalTotal (Assignment.get w) φ=true := ((Inside.Channel.truth h w).mp t).2
    by_cases d : i<width φ
    · exact ⟨_,p,f d⟩
    refine ⟨Function.update (Assignment.get w) i b,?_,Function.update_self _ _ _⟩
    refine Eq.trans ?_ p
    apply CNF.evalTotal_eq_of_agree_internal
    intro c g l k
    have u : l.var<width φ := Nat.lt_succ_of_le
      (((Clause.var_le_maxVar k).trans (CNF.clause_maxVar_le_maxVar g)).trans
        (CNF.maxVar_le_encode_length _))
    exact Function.update_of_ne (ne_of_lt (u.trans_le (le_of_not_gt d))) _ _
  rintro ⟨a,t,f⟩
  refine ⟨Assignment.ofFn (width φ) a,(Inside.Channel.truth h _).mpr ⟨?_,?_⟩,fun l => ?_⟩
  · rw [Assignment.ofFn_length];exact le_rfl
  · rw [←CNF.evalTotal_get_internal,Filling.writes]
    exact (Chambers.full t).2
  rw [Assignment.ofFn_get a (show i<width φ from l),f]

theorem tail (h : x∈ThreeSAT.language) : free x (x.length+1) := by
  obtain ⟨w,t⟩ := (ThreeSAT.mem_language_iff_witness _).mp h
  exact fun i u b => ⟨w,t,fun k => (not_lt_of_ge u k).elim⟩
theorem eventually (h : x∈ThreeSAT.language) : ∃ m, free x m := ⟨_,tail h⟩
def count (x : W) := if h : x∈ThreeSAT.language then Nat.find (eventually h) else 1

theorem bound (x : W) : count x≤x.length+1 := by
  rw [count];split
  · rename_i h;exact Nat.find_min' _ (tail h)
  omega
theorem invisible (h : x∈ThreeSAT.language) : free x (count x) := by
  rw [count,dite_eq_left h];exact Nat.find_spec _
theorem least (h : x∈ThreeSAT.language) (p : free x j) : count x≤j := by
  rw [count,dite_eq_left h];exact Nat.find_min' _ p
theorem early (h : x∈ThreeSAT.language) (i : ℕ) :
    i<count x ↔ ∃ j<x.length+1, i≤j ∧ ¬both x j := by
  constructor
  · intro l
    have v : ¬free x i := fun m => l.not_ge (least h m)
    unfold free at v;push Not at v
    obtain ⟨k,t,b,r⟩ := v
    refine ⟨k,lt_of_not_ge (fun e => r (tail h k e b)),t,fun m => r ?_⟩
    cases b;exact m.1;exact m.2
  rintro ⟨j,_,t,n⟩
  exact lt_of_not_ge (fun l => n ⟨invisible h _ (l.trans t) _,invisible h _ (l.trans t) _⟩)

theorem same_count (h : same x y) : count x=count y := by
  have e : x∈ThreeSAT.language ↔ y∈ThreeSAT.language := by
    rw [←solution x 0,←solution y 0]
    exact exists_congr (h _)
  by_cases t : x∈ThreeSAT.language
  · have u := e.mp t
    exact le_antisymm (least t (fun i l b => (h _ _).mpr (invisible u i l b)))
      (least u (fun i l b => (h _ _).mp (invisible t i l b)))
  simp [count,t,mt e.mpr t]

def column (b : Bool) (x : W) :=
  Assignment.ofFn (count x) (fun i => decide (¬supported x i b))
def print (u v : W) := board (Elevator.Middle.one false) (jobs false u v)
def compress (x : W) := print (column false x) (column true x)

theorem shape (x : W) (b : Bool) : (column b x).length=count x := Assignment.ofFn_length _ _
theorem read (x : W) (b : Bool) (t : i<count x) :
    Assignment.get (column b x) i=decide (¬supported x i b) := Assignment.ofFn_get _ t
theorem actual (u v : W) :
    col false (print u v)=u ∧ col true (print u v)=v := by
  simp [print,board,jobs,col]
theorem parsed (x : W) (b : Bool) : col b (compress x)=column b x := by
  cases b;exact (actual _ _).1;exact (actual _ _).2

theorem factors (h : same x y) : compress x=compress y := by
  have q (b) : column b x=column b y := by
    apply List.ext_getElem
    · rw [shape,shape,same_count h]
    intro i _ _
    simp only [column,Assignment.ofFn,List.getElem_map,List.getElem_range]
    exact decide_eq_decide.mpr (not_congr (h _ _))
  rw [compress,compress,q,q]
end
end KnotRoundTrip.Next.Overall
