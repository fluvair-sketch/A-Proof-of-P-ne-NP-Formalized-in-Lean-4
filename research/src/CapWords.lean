import CapForm

/-! The position N of Z is flipped exactly on the 00 sector of
the second arm. On short words the toggle is still an involution.
Every actual yes certificate has to extend beyond S. -/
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

open Seam (toggleAt)
def flag (d : Bool) (z w : W) :=
  d && (!Assignment.get w (1+N z) && !Assignment.get w (2+N z))
def flip (d : Bool) (z w : W) := if flag d z w then toggleAt (N z) w else w
theorem fp {Z V : W → W} (d : Bool) (p : Z∈FP) (q : V∈FP) :
    (fun t => flip d (Z t) (V t))∈FP := by
  have l := size_fp.comp p
  have b := (FPPred.getBit q ((UnaryFn.const 1).add l)).not.and
    (FPPred.getBit q ((UnaryFn.const 2).add l)).not
  have h : FPPred (fun x => flag d (Z x) (V x)=true) := by
    refine ((FPPred.const (d=true)).and b).of_iff fun x => ?_
    simp [flag,Assignment.get]
  exact h.ite_mem_FP (Seam.toggle_fp q l) q
theorem rest (d : Bool) (z w : W) (k : i≠N z) :
    Assignment.get (flip d z w) i=Assignment.get w i := by
  unfold flip;split
  · exact Seam.other _ k
  rfl
theorem keep (d : Bool) (z w : W) : flag d z (flip d z w)=flag d z w := by
  rw [flag,rest _ _ _ (by omega),rest _ _ _ (by omega)];rfl
theorem twice (d : Bool) (z : W) : Function.Involutive (flip d z) := by
  intro w
  rw [flip,keep,flip];split
  · exact Seam.twice _ _
  rfl
theorem size (d : Bool) (z w : W) : (flip d z w).length=w.length := by
  unfold flip;split
  · exact Seam.same_length _ _
  rfl
theorem read (d : Bool) (l : N z<w.length) :
    Assignment.get (flip d z w) (N z)=(Assignment.get w (N z) ^^ flag d z w) := by
  rw [flip];split
  · rename_i e;rw [Seam.get_at l,e,Bool.xor_true]
  rename_i e;rw [Bool.eq_false_iff.mpr e,Bool.xor_false]

theorem law (d : Bool) (l : N z<w.length) :
    let a := inside z (Assignment.get w)
    let b := inside z (Assignment.get (flip d z w))
    Square.rule d (a 0) (a 1) (a 2) ↔ rule d (b 0) (b 1) (b 2) := by
  simp only [Fold.first,Fold.later,zero_add,read d l,rest d z w (by omega : 1+N z≠N z),
    rest d z w (by omega : 2+N z≠N z),flag,Square.rule,rule]
  cases d <;> cases Assignment.get w (N z) <;> cases Assignment.get w (1+N z) <;>
    cases Assignment.get w (2+N z) <;> decide

theorem internal (h : ∀ i, i≠N z → a i=b i)
    (e : Square.rule d (inside z a 0) (inside z a 1) (inside z a 2) ↔
        rule d (inside z b 0) (inside z b 1) (inside z b 2)) :
    Expand.solution d z a ↔ accepts d z b := by
  have u (i : ℕ) (t : 1 ≤ i) : inside z a i=inside z b i := h _ (by omega : i+N z≠N z)
  have l : legal z a ↔ legal z b := ⟨fun p => transfer p fun _ q => (h _ q.ne).symm,
    fun p => transfer p fun _ q => h _ q.ne⟩
  have g : Expand.watches z a ↔ Expand.watches z b := by
    rw [Expand.watches,Expand.watches,h _ (by omega : 2+N z≠N z),h _ (by omega : 3+N z≠N z)]
    exact imp_congr_right fun _ => imp_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun t => by rw [h i t.ne]
  have p : CNF.evalTotal (inside z a) (core (challenge z))=true ↔
      CNF.evalTotal (inside z b) (core (challenge z))=true :=
    ⟨Expand.control z (fun t => (u 3 (by decide)).symm.trans t) (fun t => (u 2 (by decide)).symm.trans t)
      (fun _ q => u _ (by omega)),
     Expand.control z (fun t => (u 3 (by decide)).trans t) (fun t => (u 2 (by decide)).trans t)
      (fun _ q => (u _ (by omega)).symm)⟩
  rw [Expand.solution,accepts,Expand.valid,valid,l,g,e,p,u 1 le_rfl,u 3 (by decide),u 4 (by decide)]
end
end KnotRoundTrip.Next.Overall.Cap
