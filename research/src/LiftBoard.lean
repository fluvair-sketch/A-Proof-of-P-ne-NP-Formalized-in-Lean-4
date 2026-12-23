import LiftData
import RealReturn

/-! The leading prefix may contain an arbitrary original SAT assignment.
Only the last eight bits vary. Their parity alignment protects native
slot reports. The power-of-two radius protects the entire public wire. -/
namespace BarrierRoundTrip.Lift
open Complexity Complexity.SAT
open PNP.TriangleSimulation (signature)
open PNP.PrefixLanguage (Live)
open Weave.OddCube (Corner origin add)
open SecondExchange
open FixedTests (packed)
open PanelFormula (candidate length_candidate)
open scoped Classical
noncomputable section

def root (φ : CNF) : LivePairs.Query := ((padded φ).encode,[])
def rows (p : W) : Panel 7 := fun i j => p ++ RealBoards.board i j

theorem slot_match (z p : W) (even : p.length % 2 = 0) (x y : Corner) :
    signature 2 (Complexity.pair z (p ++ candidate x)) =
    signature 2 (Complexity.pair z (p ++ candidate y)) := by
  apply PairedCone.same
  refine ⟨by simp only [List.length_append,length_candidate],
    by rw [List.length_append,length_candidate];omega,?_⟩
  intro j odd
  by_cases inside : j < p.length
  · rw [List.getElem?_append_left inside,List.getElem?_append_left inside]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
  by_cases short : j-p.length < 8
  · rcases (show j-p.length=1 ∨ j-p.length=3 ∨ j-p.length=5 ∨ j-p.length=7 by omega)
      with e|e|e|e <;> rw [e] <;> rfl
  · rw [List.getElem?_eq_none (by rw [length_candidate];omega),
        List.getElem?_eq_none (by rw [length_candidate];omega)]

theorem row_len (p : W) (i j : Slot 7) : (rows p i j).length = p.length+8 := by
  rw [rows,List.length_append,RealBoards.board,length_candidate]

private theorem length_code {m : ℕ} (a : Pool m) (d : ℕ)
    (h : ∀ i, (a i).length = d) : (code m a).length = (2*d+2)*m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h,ih _ (fun i => h i.succ),Nat.mul_succ]
    exact Nat.add_comm _ _

theorem joint_len (φ : CNF) (p : W) (i : Slot 7) :
    (wire (packed (root φ)) (rows p i)).length + 2 =
      4*(padded φ).encode.length + 24 + 16*(p.length+8) := by
  rw [wire,packed,pair_length,pair_length,pair_length,
    length_code (m:=7) (fun j => rows p i (some j)) _ (fun j => row_len p i (some j)),
    row_len]
  unfold root
  dsimp only [List.length_nil]
  omega

theorem build (φ : CNF) (p : W) (n : ℕ) (even : p.length % 2 = 0)
    (pow : 4*(padded φ).encode.length + 24 + 16*(p.length+8) = 2^n)
    (live : ∀ x : Corner, Live (padded φ).encode (p++candidate x) ↔ x = origin) :
    Square 2 (root φ) (rows p) := by
  have lab (i j : Slot 7) : LivePairs.yes (cell (root φ) (rows p) i j) ↔ j=i := by
    have eq : ∀ a b : Corner, add a b = origin ↔ b=a := by decide
    exact (live _).trans ((eq (e.symm i) (e.symm j)).trans e.symm.injective.eq_iff)
  have cap : p.length+8 ≤ (root φ).1.length+1 := by
    obtain ⟨w,h,pre⟩ := (live origin).mpr rfl
    have le := pre.length_le.trans (ThreeSAT.witness_length_le _ _ h)
    rw [List.length_append,length_candidate] at le
    exact le
  refine ⟨fun i => ⟨⟨_,cap,fun j => ⟨List.nil_prefix,row_len p i j⟩⟩,lab i⟩,?_,?_,
    fun i j t => slot_match _ p even _ _⟩
  · intro i j
    unfold obs wire
    apply PowerCone.paired _ _ _ _ n ((joint_len φ p i).trans pow)
    exact Nat.add_right_cancel ((joint_len φ p i).trans (joint_len φ p j).symm)
  · intro i j t h
    exact (RealBoards.square 0).2.2.1 i (List.append_cancel_left h)

/-- The varying prefix has not been used to smuggle in a level-three
collision. Even an arbitrarily long common prefix cannot hide this tail. -/
theorem expires (φ : CNF) (p : W) {k : ℕ} (high : 3 ≤ k) :
    ¬ Square k (root φ) (rows p) := by
  intro sq
  let j : Corner := (false,false,true)
  have eq := LivePairs.lower high (sq.2.2.2 (e origin) (e j) (e origin))
  simp only [cell,rows,RealBoards.board,Equiv.symm_apply_apply] at eq
  let u := delimit (root φ).1 ++ p ++ [true,false,true,false,false,false]
  have endAt (b : Bool) : Complexity.pair (root φ).1 (p ++ candidate (false,false,b)) =
      u ++ [!b,false] := by
    unfold u Complexity.pair
    simp only [List.append_assoc]
    rfl
  change signature 3 (Complexity.pair (root φ).1 (p ++ candidate (false,false,false))) =
    signature 3 (Complexity.pair (root φ).1 (p ++ candidate (false,false,true))) at eq
  rw [endAt,endAt] at eq
  exact ReadEnd.signature_ends_ne u u eq

end
end BarrierRoundTrip.Lift

#print axioms BarrierRoundTrip.Lift.build
#print axioms BarrierRoundTrip.Lift.expires
