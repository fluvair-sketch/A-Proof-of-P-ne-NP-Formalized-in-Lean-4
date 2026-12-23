import DoublePass
import PowerCone
import PanelFormula

/-! An unbounded family of actual exact 3CNF roots. Both the per-slot
reports and the reports on the entire public board agree at level two.
One constant program solves all the roots. The fixed panel splits at
level three. No assertion excludes other panels on those roots. -/
namespace BarrierRoundTrip.RealBoards
open Complexity Complexity.SAT
open LivePairs (Query yes view)
open FixedTests (packed)
open Weave.OddCube (Corner origin add add_left_cancel)
open SecondExchange
open PanelFormula (formula candidate length_formula length_candidate)
open scoped Classical
noncomputable section

def pad : ℕ → CNF
  | 0 => []
  | n+1 => [[⟨true,0⟩,⟨false,0⟩,⟨true,2^(n+7)-71⟩]]

def form (n : ℕ) := formula ++ pad n
def root (n : ℕ) : Query := ((form n).encode,[])
def board : Panel 7 := fun i j => candidate (add (e.symm i) (e.symm j))

theorem length (n : ℕ) : (root n).1.length + 38 = 2^(n+7) := by
  change (CNF.encode (formula ++ pad n)).length + 38 = _
  rw [CNF.encode_append,List.length_append,length_formula]
  cases n with
  | zero => rfl
  | succ n =>
    have len : (pad (n+1)).encode.length = 14 + 2*(2^(n+7)-71) := by
      simp only [pad,CNF.length_encode,Clause.length_encode,List.foldr_cons,
        List.foldr_nil,Lit.encodeRaw_length]
      omega
    have h : 128 ≤ 2^(n+7) :=
      (show 128=2^7 by rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [len,show n.succ+7=n+7+1 by omega,Nat.pow_succ 2 (n+7)]
    omega

theorem different : Function.Injective root := by
  intro i j eq
  have h := length i
  rw [eq,length] at h
  rcases lt_trichotomy i j with less|same|more
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show i+7 < j+7 by omega)) h.symm).elim
  · exact same
  · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show j+7 < i+7 by omega)) h).elim

theorem size (n : ℕ) : 90 ≤ (root n).1.length := by
  have h := length n
  have lo : 128 ≤ 2^(n+7) :=
    (show 128=2^7 by rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem all_eval (n : ℕ) (w : List Bool) : CNF.eval w (form n) = CNF.eval w formula := by
  have neutral : CNF.eval w (pad n) = true := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [pad,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval]
      cases Assignment.get w 0 <;> simp
  unfold form CNF.eval
  rw [List.all_append]
  exact (congrArg (fun b => CNF.eval w formula && b) neutral).trans (Bool.and_true _)

theorem accepted (n : ℕ) : ThreeSAT.Witness (root n).1 (candidate origin) := by
  have syntaxOk : (form n).Is3CNF := by
    intro c mem
    rcases List.mem_append.mp mem with old|new
    · exact (show formula.Is3CNF by decide) c old
    · cases n with
      | zero => contradiction
      | succ n => rw [List.mem_singleton.mp new];rfl
  refine ⟨⟨form n,rfl,?_,(all_eval n _).trans rfl⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr syntaxOk⟩
  rw [length_candidate]
  have := size n
  omega

theorem live (n : ℕ) (x : Corner) : yes ((root n).1,candidate x) ↔ x = origin := by
  constructor
  · rintro ⟨w,⟨⟨g,h,_,sat⟩,_⟩,t,ht⟩
    have eq : form n = g := CNF.encode_injective h
    subst g
    rw [all_eval,← ht] at sat
    exact PanelFormula.eval_forced x t sat
  · rintro rfl
    exact ⟨_,accepted n,List.prefix_rfl⟩

theorem real (n : ℕ) : Realizes (root n) board := by
  intro i
  refine ⟨⟨8,by have := size n;omega, fun j => ⟨List.nil_prefix,length_candidate _⟩⟩, ?_⟩
  intro j
  have eq : ∀ a b : Corner, add a b = origin ↔ b=a := by decide
  exact (live n _).trans ((eq (e.symm i) (e.symm j)).trans e.symm.injective.eq_iff)

private theorem code_length {m : ℕ} (p : Pool m) (ok : ∀ i, (p i).length = 8) :
    (code m p).length = 18*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [code,pair_length,ok,ih _ (fun i => ok i.succ)]
    omega

theorem radius (n : ℕ) (i : Slot 7) :
    (wire (packed (root n)) (board i)).length + 2 = 2^(n+9) := by
  rw [wire,packed,pair_length,pair_length,pair_length,
    code_length (m:=7) (fun j => board i (some j)) (fun _ => length_candidate _)]
  have a : (board i none).length = 8 := length_candidate _
  have b : (root n).2.length = 0 := rfl
  have t := length n
  rw [show n+9=n+7+2 by omega,Nat.pow_add]
  omega

theorem together (n : ℕ) : Together 2 (root n) board := by
  intro i j
  unfold obs wire
  apply PowerCone.paired _ _ _ _ (n+9) (radius n i)
  exact Nat.add_right_cancel ((radius n i).trans (radius n j).symm)

theorem square (n : ℕ) : Square 2 (root n) board := by
  refine ⟨real n,together n,?_,fun i j t => PanelFormula.match2_any _ _ _⟩
  intro i j t h
  have eq := congrArg (add (e.symm i)) (PanelFormula.injective h)
  rw [add_left_cancel,add_left_cancel] at eq
  exact e.symm.injective eq

theorem exact_level (n k : ℕ) : Square k (root n) board ↔ k ≤ 2 := by
  constructor
  · intro sq
    by_contra! high
    let j : Corner := (false,false,true)
    have eq := LivePairs.lower (show 3 ≤ k by omega) (sq.2.2.2 (e origin) (e j) (e origin))
    simp only [cell,board,Equiv.symm_apply_apply] at eq
    exact PanelFormula.split3_any _ eq
  · intro le
    exact weaken le (square n)

theorem in_stack (n : ℕ) : packed (root n) ∈ BarrierRoundTrip.Board.language 2 :=
  (BarrierRoundTrip.Board.packed_iff _ _).mpr ⟨board,square n⟩

theorem infinitely_many : (BarrierRoundTrip.Board.language 2).Infinite := by
  have inj : Function.Injective (fun n => packed (root n)) := by
    intro i j eq
    apply different
    simpa only [BarrierRoundTrip.Board.original] using congrArg BarrierRoundTrip.Board.root eq
  exact (Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨n,rfl⟩;exact in_stack n)

def fixed : CheckedMenu.Program := ⟨fun _ => candidate origin,constFn_mem_FP _⟩

theorem solved (n : ℕ) :
    CheckedMenu.good fixed (root n) ∧
    (∀ i j, CheckedMenu.good fixed (cell (root n) board i j) ↔ i=j) ∧
    total K15Code.f (truthRow (root n) board) = 1 ∧
    ∀ d, total K15Code.f (readRows (root n) board 2 d) = 0 := by
  refine ⟨⟨accepted n,List.nil_prefix⟩,?_,spatial _ _ _ (square n)⟩
  intro i j
  constructor
  · intro h
    exact (((real n i).2 j).mp (CheckedMenu.sound _ _ h)).symm
  · rintro rfl
    have zero : ∀ a : Corner, add a a = origin := by decide
    refine ⟨accepted n,?_⟩
    change candidate (add _ _) <+: candidate origin
    rw [zero]
end
end BarrierRoundTrip.RealBoards

#print axioms BarrierRoundTrip.RealBoards.radius
#print axioms BarrierRoundTrip.RealBoards.square
#print axioms BarrierRoundTrip.RealBoards.exact_level
#print axioms BarrierRoundTrip.RealBoards.infinitely_many
#print axioms BarrierRoundTrip.RealBoards.solved
