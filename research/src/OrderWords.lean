import OrderReal

/-! Reversible word-level map. It reads at most three leading bits
to decide whether to complement the first. Every high word, every
word length, every visible coordinate and the switch are unchanged. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def move (w : W) := if Spot.wire w then w else Thread.flip w

theorem later (w : W) {i : ℕ} (h : 1≤ i) :
    Assignment.get (move w) i=Assignment.get w i := by
  rw [move];split
  · rfl
  cases w with
  | nil => rfl
  | cons v t => cases i with
    | zero => contradiction
    | succ i => rfl

theorem keeps (w : W) : Spot.wire (move w)=Spot.wire w := later _ (by decide)
theorem twice : Function.Involutive move := by
  intro w
  rw [move,keeps]
  cases t : Spot.wire w <;> simp [move,t,Thread.twice]
theorem length (w : W) : (move w).length=w.length := by rw [move];split <;> simp
theorem fast : move∈FP :=
  (FPPred.getBit id_mem_FP (UnaryFn.const 2)).ite_mem_FP id_mem_FP Thread.public_flip
theorem listed (z w : W) :
    forget z (move w)=forget z w ∧ (∀ v, k15 (move w) v ↔ k15 w v) := by
  refine ⟨?_,fun v => by rw [k15,k15,keeps]⟩
  have u : cut z=(cut z-1)+1 := by have := spacer z;omega
  rw [forget,forget,u,move]
  split
  · rfl
  cases w <;> rfl

theorem labels (d : Bool) {z w : W} (h : ThreeSAT.Witness (code d z) w) :
    Assignment.get w 1=true ∧ Assignment.get w 0=(if d then true else Spot.wire w) := by
  have p := ((Inside.Channel.truth (exact _ _) _).mp h).2
  exact ((eval d z (Assignment.get w)).mp p).1

theorem transformed (z w : W) :
    ThreeSAT.Witness (code true z) (move w) ↔ ThreeSAT.Witness (code false z) w := by
  have l : (print true z).encode.length=(print false z).encode.length :=
    (len true z).trans (len false z).symm
  rw [code,code,Inside.Channel.truth (exact _ _),Inside.Channel.truth (exact _ _),l,length,
    ←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,eval,eval,
    tail (a:=Assignment.get (move w)) (b:=Assignment.get w)
      (fun i t => later w (by omega)) z,later w (i:=1) le_rfl]
  cases w with
  | nil =>
    exact iff_of_false (fun h => Bool.false_ne_true h.2.1.1)
      (fun h => Bool.false_ne_true h.2.1.1)
  | cons a w =>
    apply and_congr_right;intro _
    apply and_congr_left;intro _
    apply and_congr_right;intro _
    change Assignment.get (move (a::w)) 0=true ↔ a=Spot.wire (a::w)
    rw [move]
    cases a <;> cases Spot.wire (_::w) <;> simp [Assignment.get,Thread.flip]

theorem backwards (z w : W) :
    ThreeSAT.Witness (code false z) (move w) ↔ ThreeSAT.Witness (code true z) w := by
  rw [←transformed,twice w]

theorem answers (d : Bool) (z : W) : code d z∈ThreeSAT.language ↔ asks z := by
  have eq : code d z∈ThreeSAT.language ↔ (old d z).encode∈ThreeSAT.language := by
    have h : (old d z).Is3CNF := by
      rw [old];split;exact typed _;exact shape _ _
    rw [code,ThreeSAT.encode_mem_language_iff,ThreeSAT.encode_mem_language_iff,
      and_iff_right (exact _ _),and_iff_right h,CNF.satisfiable_iff_functionSatisfiable_internal,
      CNF.satisfiable_iff_functionSatisfiable_internal]
    constructor
    · rintro ⟨a,t⟩
      refine ⟨_,(translation d z (reflect d a)).mp ?_⟩
      rwa [undo d a]
    exact fun ⟨a,t⟩ => ⟨_,(translation _ _ _).mpr t⟩
  rw [eq]
  cases d
  · exact answer true z
  exact decision z

end
end KnotRoundTrip.Next.Spot.Ordered
