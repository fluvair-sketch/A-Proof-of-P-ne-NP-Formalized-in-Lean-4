import QuartetSharp
import QuartetDefect
import FourthConclusion
import AnySelection

/-! Use the complete four-control P board as the only input. The printed 3-CNF ends in the old six-bit public suffix. It is copied verbatim into the selector construction before any local test. The price counted here is activated Y gates, not the arithmetic charge or the time of a machine. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

theorem native_id {φ : CNF} (v : φ.Is3CNF) (n : ℕ) : (CNF.to3Aux n φ).1=φ := by
  induction φ generalizing n with
  | nil => rfl
  | cons c f ih =>
    have ok : CNF.Is3CNF f := fun k l => v k (List.mem_cons_of_mem _ l)
    obtain ⟨u,w,p,rfl⟩ := List.length_eq_three.mp (v c (List.mem_cons_self ..))
    simp only [CNF.to3Aux,Clause.to3CNF,ih ok,List.cons_append,List.nil_append]

def payload (s : Bool) (z : W) := Tandem.middle (Fourth.Tail.output s z)
def printedBoard (s : Bool) (z : W) := AnyTicket.middle (payload s z)
theorem payload_fp (s : Bool) : payload s∈FP := mem_FP_comp (Fourth.Tail.fp s) Tandem.start_fp
theorem printed_fp (s : Bool) : printedBoard s∈FP := mem_FP_comp (payload_fp s) middle_fp
theorem loaded (s : Bool) (z : W) : Tandem.message (payload s z)=Fourth.Tail.output s z := by
  rw [payload,Tandem.message,Tandem.middle,Overall.hit,Overall.fixed,(Overall.actual _ _).1,
    Fourth.Tail.output,ThreeSAT.reduction,CNF.decode?_encode]
  simp only [native_id (Fourth.Tail.typed s z)]
theorem nonempty (s : Bool) (z : W) : 0<Tandem.span (payload s z) := by
  rw [Tandem.span,loaded,Fourth.Tail.same_prefix,List.length_append,Fourth.Tail.ending]
  simp
theorem entered (s : Bool) (z : W) :
    Tandem.test (payload s z) ↔ Fourth.Tail.output s z∈ThreeSAT.language := by
  rw [payload,Tandem.middle,Tandem.original,Fourth.Tail.output,CNFSAT.encode_mem_language_iff,
    ThreeSAT.encode_mem_language_iff,and_iff_right (Fourth.Tail.typed _ _)]
theorem occupancy (x : W) (s : Bool) :
    Tandem.test (payload s (Fourth.middle x)) ↔ Fourth.slots (Fourth.middle x) s=20 := by
  rw [entered]
  cases s
  · exact iff_of_true (Fourth.Tail.left _) (Fourth.counts _).1
  rw [Fourth.Tail.right,(Fourth.counts x).2]
  by_cases v : x∈SAT.language <;> simp [v]
theorem truthful (x : W) (s : Bool) :
    (∃ z, printedBoard s (Fourth.middle x)=Scope.Arity.word z) ↔
      Fourth.slots (Fourth.middle x) s=20 :=
  (certified (Fourth.Tail.output s (Fourth.middle x))).trans
    ((Tandem.original (Fourth.Tail.output s (Fourth.middle x))).symm.trans (occupancy x s))

def possible4 (z : W) := ∃ F, honest z F ∧ cost F 0=4
theorem realized (s : Bool) (z : W) :
    possible4 (payload s z) ↔ Tandem.test (payload s z) :=
  (incompatibility (nonempty s z)).2.2

theorem difference (x : W) :
    let z := Fourth.middle x
    possible4 (payload false z) ∧
    (possible4 (payload true z) ↔ x∈SAT.language) ∧
    (¬possible4 (payload true z) ↔ Fourth.oddSlot z) ∧
    (possible4 (payload true z) ↔ Fourth.slots z true=20) ∧
    (∀ r : ℤ, r≠0 → (possible4 (payload true z) ↔ Fourth.Collision.forces z r)) := by
  dsimp only
  have g := (realized true (Fourth.middle x)).trans ((entered true _).trans (Fourth.Tail.right x))
  exact ⟨(realized ..).mpr ((entered ..).mpr (Fourth.Tail.left _)),g,
    (not_congr g).trans (Fourth.pin_slot x).symm,(realized ..).trans (occupancy x true),
    fun _ n => g.trans (Fourth.Collision.number x n).symm⟩

theorem two_controls (x : W) :
    let z := Fourth.middle x
    ∀ s : Bool, Elevator.Middle.asks (printedBoard s z) ∧
      (∀ e : Bool, optimal (payload s z) (records e) 0) ∧
      (∀ F, optimal (payload s z) F 0 →
        (¬∃ a, supported (payload s z) F a) ∧
        ∀ a b : Bool, ∃! c, changes F 0 (a,b,c)) ∧
      ((∃ F, honest (payload s z) F) ↔ Fourth.slots z s=20) := by
  dsimp only
  intro s
  have g := nonempty s (Fourth.middle x)
  exact ⟨asked _,fun e => (incompatibility g).1 e |>.1,fun _ h =>
    ⟨no_section g h,one_at g h⟩,(honest_iff _).trans (occupancy _ _)⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
