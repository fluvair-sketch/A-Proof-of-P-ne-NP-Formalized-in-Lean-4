import SeamWhole

/-! One ordinary bit change at an explicitly computed position.
Both the verifier word and its unused suffix retain their length. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

def toggleAt : ℕ → W → W
  | _,[] => []
  | 0,b::u => (!b)::u
  | n+1,b::u => b::toggleAt n u

theorem same_length (i : ℕ) (w : W) : (toggleAt i w).length=w.length := by
  induction w generalizing i with
  | nil => rw [toggleAt]
  | cons b w ih => cases i <;> simp [toggleAt,ih]

theorem twice (i : ℕ) : Function.Involutive (toggleAt i) := by
  intro w
  induction w generalizing i with
  | nil => rw [toggleAt,toggleAt]
  | cons b w ih => cases i <;> simp [toggleAt,ih]

theorem get_at (h : i<w.length) :
    Assignment.get (toggleAt i w) i= !Assignment.get w i := by
  induction w generalizing i with
  | nil => contradiction
  | cons b u ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem other (w : W) (h : j≠i) : Assignment.get (toggleAt i w) j=Assignment.get w j := by
  induction w generalizing i j with
  | nil => rw [toggleAt]
  | cons b u ih =>
    cases i <;> cases j <;> first | contradiction | rfl | exact ih (by omega)

theorem splice (w : W) (i : ℕ) :
    toggleAt i w=if i<w.length then
       w.take i++(!Assignment.get w i)::w.drop (i+1) else w := by
  induction w generalizing i with
  | nil => simp [toggleAt]
  | cons b u ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [toggleAt,ih,List.length_cons,List.take_succ_cons,List.drop_succ_cons,
        List.cons_append]
      simp only [Nat.succ_lt_succ_iff]
      split <;> rfl

theorem toggle_fp {V : W → W} {J : W → ℕ} (v : V∈FP) (j : UnaryFn J) :
    (fun t => toggleAt (J t) (V t))∈FP := by
  have hit := FPPred.lt j (UnaryFn.length v)
  have f := take_mem_FP v j
  have e := drop_mem_FP v (j.add (UnaryFn.const 1))
  have g := (FPPred.getBit v j).not.flag_mem_FP
  refine mem_FP_of_eq (hit.ite_mem_FP (Cobham.appendFn_mem_FP f
    (Cobham.appendFn_mem_FP g e)) v) fun t => ?_
  rw [splice]
  split
  · unfold Assignment.get
    cases ((V t)[J t]?).getD false <;> simp
  rfl

def rewriteWord (G : Graph) (z v : W) :=
  if Spot.wire v then v else toggleAt (post G z) v
theorem length (G : Graph) (z v : W) : (rewriteWord G z v).length=v.length := by
  unfold rewriteWord;split
  · rfl
  exact same_length _ _
theorem rest (v : W) (h : j≠post G z) :
    Assignment.get (rewriteWord G z v) j=Assignment.get v j := by
  unfold rewriteWord;split
  · rfl
  exact other _ h
theorem signal (G : Graph) (z v : W) : Spot.wire (rewriteWord G z v)=Spot.wire v :=
  rest v (j:=2) (by have := (far G z).1;omega)
theorem reverse (G : Graph) (z : W) : Function.Involutive (rewriteWord G z) := by
  intro u
  rw [rewriteWord,signal,rewriteWord];split
  · rfl
  exact twice _ _

end
end KnotRoundTrip.Next.Seam
