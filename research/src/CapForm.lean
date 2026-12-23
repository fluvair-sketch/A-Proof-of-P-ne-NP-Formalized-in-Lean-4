import MotionExact

/-! A one-literal control: the two diagonal corners demand the
same value of Z. At d=false this is literally the original warm
board. At d=true the positive sign replaces the first negative Z.
There is no change to the challenge, addresses, marginal constraints,
variable indices, or the guard and link circuitry. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}

def header (d : Bool) : CNF :=
  [[⟨d,0⟩,Lit.pos 2,Lit.pos 1],
   [⟨d,0⟩,Lit.negVar 2,Lit.negVar 1],
   [Lit.pos 1,Lit.negVar 1,Lit.pos 1]]
def rule (d Z Y X : Bool) := X=Y → Z=d
def piece (d : Bool) (z : W) := header d++(pins++core (challenge z))
def form (d : Bool) (z : W) : CNF := base z++((piece d z).mapVar (·+N z)++links z)
def emit (d : Bool) (z : W) := (form d z).encode
def valid (d : Bool) (z : W) (a : TotalAssignment) :=
    rule d (a 0) (a 1) (a 2) ∧ (a 1=true → a 3=true) ∧
    (a 3=true ∨ a 4=true) ∧ CNF.evalTotal a (core (challenge z))=true
def accepts (d : Bool) (z : W) (a : TotalAssignment) :=
    legal z a ∧ valid d z (inside z a) ∧ Expand.watches z a

theorem warm (z : W) : form false z = Expand.form false z := rfl
theorem head_test (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (header d)=true ↔ rule d (a 0) (a 1) (a 2) := by
  simp only [header,CNF.evalTotal,Clause.evalTotal,rule,List.all_cons,List.all_nil,
    List.any_cons,List.any_nil,Lit.evalTotal,Lit.negVar,Lit.pos]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases d <;> decide
theorem meaning (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (form d z)=true ↔ accepts d z a := by
  rw [form,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    TapeCuts.eval_shift,rows,Expand.linked,piece,Pinned.eval_append,Pinned.eval_append,
    Bool.and_eq_true,Bool.and_eq_true,head_test,Expand.controls,accepts,valid]
  simp only [and_assoc,inside]
theorem typed (d : Bool) (z : W) : (form d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with l|l
  · exact Overall.typed _ _ l
  rcases List.mem_append.mp l with a|a
  · obtain ⟨u,t,rfl⟩ := List.mem_map.mp a
    have q : u.length=3 := by
      rcases List.mem_append.mp t with k|k
      · simp only [header,List.mem_cons,List.not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl <;> rfl
      exact Expand.three d z _ (List.mem_append_right _ k)
    simpa [Clause.mapVar] using q
  exact Expand.shape d z _ (List.mem_append_right _ (List.mem_append_right _ a))

theorem same (d : Bool) (z : W) : (emit d z).length=(Expand.emit d z).length := by
  simp only [emit,Expand.emit,form,Expand.form,piece,Expand.piece,CNF.encode_append,
    List.length_append,CNF.mapVar,List.map_append,header,Square.header,List.map_cons,List.map_nil,
    CNF.length_encode,List.foldr_cons,List.foldr_nil,Clause.length_encode,Clause.mapVar,
    Lit.mapVar,Lit.encodeRaw_length,Lit.negVar]
theorem bound (d : Bool) (z : W) : width (form d z)=Fold.L z :=
  (congrArg (·+1) (same d z)).trans (Fold.aligned _ _)

theorem piece_fp (d : Bool) : (fun z => (piece d z).encode)∈FP := by
  have v := Cobham.appendFn_mem_FP (constFn_mem_FP (header d).encode)
    (Cobham.appendFn_mem_FP (constFn_mem_FP pins.encode) Expand.core_fp)
  exact mem_FP_of_eq v (fun _ => by simp only [piece,CNF.encode_append])
theorem fast (d : Bool) : emit d∈FP := by
  have v := Cobham.appendFn_mem_FP base_fp
    (Cobham.appendFn_mem_FP (CodeWindows.shift_fp size_fp (piece_fp d)) Expand.link_fp)
  refine mem_FP_of_eq v fun z => ?_
  simp only [emit,form,CNF.encode_append,CodeWindows.shift_formula]
end
end KnotRoundTrip.Next.Overall.Cap
