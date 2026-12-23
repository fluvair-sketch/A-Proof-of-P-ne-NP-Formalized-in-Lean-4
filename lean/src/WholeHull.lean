import WholeFast

/-! The least product containing the original solution set.
It is printed directly from the current P board. Recompression
will return the very same board, not just its yes/no answer. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

open Elevator.Middle (allow guards clause write_clause)
def permits (z : W) (i : ℕ) : Elevator.Middle.State :=
  (!Assignment.get (col false z) i,!Assignment.get (col true z) i)
def base (z : W) : CNF := (List.range (N z)).flatMap fun i => guards (permits z i) i
def legal (z : W) (a : TotalAssignment) := ∀ i<N z, observed z i (a i)
def best (z : W) : TotalAssignment := fun i => !Assignment.get (col true z) i

theorem size_fp : UnaryFn N := UnaryFn.length (Elevator.Middle.col_fp _)
theorem base_fp : (fun z => (base z).encode)∈FP := by
  have t : FPPred (fun _ : W => true=true) := FPPred.const _
  have f : FPPred (fun _ : W => false=true) := FPPred.const _
  have h : FPPred (fun z => (!(permits (pairFst z) (pairSnd z).length).1)=true) :=
    (Elevator.Middle.at_fp false).of_iff (fun z => by simp [permits,Assignment.get,Elevator.Middle.read])
  have g : FPPred (fun z => (permits (pairFst z) (pairSnd z).length).2=true) :=
    (Elevator.Middle.at_fp true).not.of_iff (fun z => by simp [permits,Assignment.get,Elevator.Middle.read])
  apply TapeCuts.emit_array size_fp (fun z i => guards (permits z i) i)
  exact write_clause UnaryFn.index t t h
    (write_clause UnaryFn.index f f g (constFn_mem_FP []))
theorem typed (z : W) : (base z).Is3CNF := by
  intro c h
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp t with rfl|q
  · rfl
  rw [List.mem_singleton.mp q];rfl

theorem row (z : W) (i : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (guards (permits z i) i)=true ↔ observed z i (a i) := by
  simp only [guards,clause,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,permits,observed,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil]
  cases a i <;> cases Assignment.get (col false z) i <;> cases Assignment.get (col true z) i <;> decide
theorem rows (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (base z)=true ↔ legal z a := by
  unfold base legal
  rw [CNF.evalTotal,List.all_eq_true]
  constructor
  · intro h i l
    apply (row z i a).mp
    exact List.all_eq_true.mpr fun c t => h c (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr l,t⟩)
  intro h c t
  obtain ⟨i,l,u⟩ := List.mem_flatMap.mp t
  exact List.all_eq_true.mp ((row z i a).mpr (h i (List.mem_range.mp l))) c u

theorem possible (u : legal z a) : clean z := fun i p => ⟨_,u i p⟩
theorem highest (h : clean z) : legal z (best z) := by
  intro i t
  obtain ⟨b,l⟩ := h _ t
  unfold best
  cases r : Assignment.get (col true z) i
  · exact r
  cases b
  · exact l
  exact (Bool.false_ne_true (l.symm.trans r)).elim
theorem below (h : legal z a) (l : i<N z) (t : a i=true) : best z i=true := by
  have p := h _ l
  rw [t] at p
  rw [best,show Assignment.get (col true z) i=false from p];rfl
theorem transfer (h : legal z a) {b : TotalAssignment} (q : ∀ i<N z, b i=a i) : legal z b :=
  fun i t => by rw [q _ t];exact h i t

theorem choices (x : W) (i : ℕ) (b : Bool) :
    supported x i b ↔ ∃ a : TotalAssignment, legal (compress x) a ∧ a i=b := by
  constructor
  · intro t
    have p := (viable _).mpr ((solution _ _).mp ⟨_,t⟩)
    refine ⟨Function.update (best (compress x)) i b,fun j k => ?_,Function.update_self _ _ _⟩
    by_cases e : j=i
    · subst j;rw [Function.update_self];exact ((recovers _ _ _).mpr t).2
    rw [Function.update_of_ne e];exact highest p j k
  rintro ⟨a,v,rfl⟩
  have k := (viable _).mp (possible v)
  by_cases t : i<count x
  · exact (entry _ _ _ t).mp (v i (by rw [scale];exact t))
  exact invisible k i (le_of_not_gt t) _

theorem projected {φ : CNF} (p : φ.Is3CNF) (a : TotalAssignment) :
    legal (compress φ.encode) a ↔ ∀ i, ∃ v : TotalAssignment, CNF.evalTotal v φ=true ∧ v i=a i := by
  constructor
  · intro h i
    exact (semantic p _ _).mp ((choices _ _ _).mpr ⟨a,h,rfl⟩)
  intro h i t
  exact ((recovers _ _ _).mpr ((semantic p _ _).mpr (h i))).2
theorem contains {φ : CNF} (p : φ.Is3CNF) (a : TotalAssignment) (h : CNF.evalTotal a φ=true) :
    legal (compress φ.encode) a := (projected p a).mpr (fun _ => ⟨_,h,rfl⟩)

def hull (z : W) := (base z).encode
theorem hull_same (x : W) : compress (hull (compress x))=compress x := by
  apply factors
  intro i b
  rw [hull,semantic (typed _),choices x i b]
  exact exists_congr fun a => and_congr (rows _ _) Iff.rfl
theorem hull_truth (z : W) : hull z∈ThreeSAT.language ↔ clean z := by
  rw [hull,ThreeSAT.encode_mem_language_iff,and_iff_right (typed _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun ⟨_,a⟩ => possible ((rows _ _).mp a),fun t => ⟨_,(rows _ _).mpr (highest t)⟩⟩

theorem reentry (x : W) : hull (compress x)∈ThreeSAT.language ↔ x∈ThreeSAT.language :=
  (hull_truth _).trans (viable x)
end
end KnotRoundTrip.Next.Overall
