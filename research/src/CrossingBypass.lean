import ThirdWalk
import OwnSharp

/-! A bounded front end on an actual TM, with no promise input. It reads d symbols, rewinds every head, and either writes ZERO or enters the original program with all tapes restored. The description of the left program is allowed as a finite constant. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

namespace Bypass
open Elevator.Third hiding Bits
open Elevator.Third.Walk (board empty turn jump travel travel_blank not_marker)
abbrev Scan (d : ℕ) := ((Fin (d+1) × Bool) ⊕ (Bool × Bool))
abbrev Rule := ℕ → Γ → Bool
variable (M : TM j) (d : ℕ) (rule : Rule)
abbrev State (M : TM j) (d : ℕ) := Scan d ⊕ M.Q
def plan (s : Scan d) (g : Γ) : State M d × Bool × Bool :=
  match s with
  | .inl (i,f) =>
    if h : i.val<d then
      (.inl (.inl (⟨i.val+1,by omega⟩, f && rule i.val g)),true,false)
    else (.inl (.inr (f,false)),false,false)
  | .inr (f,true) => (.inr (if f then M.qhalt else M.qstart),false,f)
  | .inr (f,false) =>
    if g=Γ.start then (.inl (.inr (f,true)),true,false)
    else (.inl (.inr (f,false)),false,false)
def write (b : Bool) : Γw := if b then Γw.zero else Γw.blank
def wrap : TM j where
  Q := State M d
  qstart := .inl (.inl (0,true))
  qhalt := .inr M.qhalt
  δ := fun q a w o => match q with
    | .inl s =>
      let f := plan M d rule s a
      (f.1,fun _ => Γw.blank,write f.2.2,turn f.2.1 a,fun i => turn f.2.1 (w i),turn f.2.1 o)
    | .inr r =>
      let f := M.δ r a w o
      (.inr f.1,f.2)
  δ_right_of_start := by
    rintro (s|r) a w o
    · exact ⟨fun h => ite_eq_left (Or.inr h),fun _ h => ite_eq_left (Or.inr h),
        fun h => ite_eq_left (Or.inr h)⟩
    · exact M.δ_right_of_start r a w o

variable (x : Bits)
def place (q : State M d) (i : ℕ) : Cfg j (wrap M d rule).Q :=
  ⟨q,board x i,fun _ => empty i,empty i⟩
theorem go (s : Scan d) (i : ℕ) {b : Bool} {q : State M d}
    (p : plan M d rule s (tape x i)=(q,b,false)) (back : b=false → 0 < i) :
    (wrap M d rule).step (place M d rule x (.inl s) i) = some (place M d rule x q (jump i b)) := by
  rw [TM.step,ite_eq_right (show (place M d rule x (.inl s) i).state≠(wrap M d rule).qhalt by
    change (Sum.inl s : State M d)≠Sum.inr M.qhalt;intro e;cases e)]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · exact congrArg Prod.fst p
  · change (board x i).move (turn (plan M d rule s (tape x i)).2.1 (tape x i))=_
    rw [p];exact travel x i b back
  · funext k
    change (empty i).writeAndMove Γ.blank (turn (plan M d rule s (tape x i)).2.1 (empty i).read)=_
    rw [p];exact travel_blank i b back
  change (empty i).writeAndMove (write (plan M d rule s (tape x i)).2.2).toΓ
    (turn (plan M d rule s (tape x i)).2.1 (empty i).read)=_
  rw [p];exact travel_blank i b back

def flag (rule : Rule) (x : Bits) : ℕ → Bool
 | 0 => true
 | i+1 => flag rule x i && rule i (tape x i)
theorem forward (i : ℕ) (l : i≤d) :
    (wrap M d rule).reachesIn i ((wrap M d rule).initCfg x)
      (place M d rule x (.inl (.inl (⟨i,by omega⟩,flag rule x i))) i) := by
  induction i with
  | zero => exact .zero
  | succ i ih =>
    apply TM.reachesIn_snoc (ih (by omega))
    refine go M d rule x _ i (b:=true) ?_ (by simp)
    simp only [plan,dite_eq_left (by omega : i<d),flag]

theorem rewind (b : Bool) (i : ℕ) :
    (wrap M d rule).reachesIn (i+1) (place M d rule x (.inl (.inr (b,false))) i)
      (place M d rule x (.inl (.inr (b,true))) 1) := by
  induction i with
  | zero =>
    exact .step (go M d rule x _ 0 (b:=true) (q:=.inl (.inr (b,true))) rfl (by simp)) .zero
  | succ i ih =>
    exact .step (go M d rule x _ (i+1) (b:=false) (q:=.inl (.inr (b,false)))
      (by simp [plan,not_marker x (Nat.succ_pos i)]) (fun _ => Nat.succ_pos _)) ih

end Bypass

end
end KnotRoundTrip.Next.Crossing
