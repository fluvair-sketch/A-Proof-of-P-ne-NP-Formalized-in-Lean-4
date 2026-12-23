import StaticLogic
import PinnedBoard

/-! Real level-two observations on prefixes c(i+j) ++ a. All choices of
a of the designated length share the same root and the same public row
observations. Within an address, native column observations also agree. -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open Pinned (easy switch alternate)
open Weave.OddCube (Corner origin add add_left_cancel)
open PanelFormula (candidate)
open TapeCuts (possible)
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

def rows (c : Corner → W) (a : W) := Pinned.make (fun x => c x ++ a)
def main (a : W) := rows candidate a
def other (a : W) := rows alternate a

def template (c : Corner → W) :=
  (∀ x, (c x).length = 8) ∧ Function.Injective c ∧
  ∀ x y j, j % 2 = 1 → (c x)[j]? = (c y)[j]?

theorem first : template candidate := by
  refine ⟨PanelFormula.length_candidate,PanelFormula.injective,fun x y j h => ?_⟩
  by_cases le : j < 8
  · rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> rfl
  · rw [List.getElem?_eq_none (show (candidate x).length ≤ j from Nat.le_of_not_lt le),
        List.getElem?_eq_none (show (candidate y).length ≤ j from Nat.le_of_not_lt le)]

theorem second : template alternate := by
  refine ⟨fun _ => rfl,fun i j h =>
    (by decide : ∀ a b, alternate a = alternate b → a=b) i j h,fun x y j h => ?_⟩
  by_cases le : j < 8
  · rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> rfl
  · rw [List.getElem?_eq_none (show (alternate x).length ≤ j from Nat.le_of_not_lt le),
        List.getElem?_eq_none (show (alternate y).length ≤ j from Nat.le_of_not_lt le)]

private theorem equal_cols {c : Corner → W} (hc : template c) (z a : W)
    (even : a.length % 2 = 0) (x y : Corner) :
    view 2 (z,c x++a) = view 2 (z,c y++a) := by
  apply PairedCone.same
  change PairedCone.Alternate (c x++a) (c y++a)
  refine ⟨by simp only [List.length_append,hc.1],
    by rw [List.length_append,hc.1];omega,?_⟩
  intro j odd
  by_cases lt : j < 8
  · rw [List.getElem?_append_left (lt.trans_eq (hc.1 x).symm),
      List.getElem?_append_left (lt.trans_eq (hc.1 y).symm)]
    exact hc.2.2 _ _ _ odd
  · rw [List.getElem?_append_right ((hc.1 x).trans_le (Nat.le_of_not_gt lt)),
        List.getElem?_append_right ((hc.1 y).trans_le (Nat.le_of_not_gt lt)),
        hc.1,hc.1]

private theorem pool_len {d m : ℕ} (p : Pool m) (h : ∀ i, (p i).length = d) :
    (code m p).length = (2*d+2)*m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h,ih _ (fun i => h i.succ),Nat.mul_succ];omega

theorem row_length {c : Corner → W} (hc : template c) (a : W) (i j : Slot 7) :
    (rows c a i j).length = 8+a.length := by
  rw [rows,Pinned.make,List.length_append,hc.1]

def exponent (φ : CNF) (m : ℕ) := Nat.size (target (Pinned.exact3 φ).encode.length m) + 2 + 2

theorem radius {c : Corner → W} (hc : template c) (φ : CNF) (m : ℕ)
    (a : W) (len : a.length=m) (i : Slot 7) :
    (wire (packed (root φ m)) (rows c a i)).length+2 = 2^exponent φ m := by
  rw [wire,packed,pair_length,pair_length,pair_length,
    pool_len (m:=7) (fun j => rows c a i (some j)) (fun j => row_length hc a i (some j)),
    row_length hc,exponent,Nat.pow_add _ _ 2,← power]
  unfold root
  dsimp only [List.length_nil]
  omega

theorem common_rows {c d : Corner → W} (hc : template c) (hd : template d)
    (φ : CNF) (m : ℕ) (a b : W) (ha : a.length=m) (hb : b.length=m)
    (i j : Slot 7) :
    obs 2 (packed (root φ m)) (rows c a i) = obs 2 (packed (root φ m)) (rows d b j) := by
  have u := radius hc φ m a ha i
  have v := radius hd φ m b hb j
  unfold obs wire
  exact PowerCone.paired _ _ _ (Nat.add_right_cancel (u.trans v.symm)) _ u

theorem geometry {c : Corner → W} (hc : template c) (φ : CNF) (a : W)
    (even : a.length % 2 = 0) : Board.geometry 2 (root φ a.length) (rows c a) := by
  refine ⟨fun i => ⟨_,long φ _,fun j => ⟨List.nil_prefix,row_length hc a i j⟩⟩,
    common_rows hc hc φ _ a a rfl rfl,?_,fun i j t => equal_cols hc _ a even _ _⟩
  intro i j t h
  have firstPart := List.append_inj_left h (show
    (c (add (e.symm i) (e.symm j))).length = (c (add (e.symm i) (e.symm t))).length from
    (hc.1 _).trans (hc.1 _).symm)
  have eq := congrArg (add (e.symm i)) (hc.2.1 firstPart)
  rw [add_left_cancel,add_left_cancel] at eq
  exact e.symm.injective eq

theorem live_main (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length) (x : Corner) :
    Live (formula φ a.length).encode (candidate x ++ a) ↔
      x = origin ∨ x = switch ∧ possible φ a := by
  constructor
  · intro hit
    obtain ⟨t,c0,c2,_,c6⟩ := necessary φ _ a rfl hit
    rcases x with ⟨b,c,d⟩
    cases b
    · cases c
      · cases d
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl,c6.resolve_left (fun impossible => Bool.false_ne_true impossible)⟩
      · exact (Bool.false_ne_true c2).elim
    · exact (Bool.false_ne_true c0).elim
  · rintro (rfl|⟨rfl,sat⟩)
    · exact ⟨_,diagonal φ a small,List.prefix_rfl⟩
    · exact reopened φ a small sat

theorem live_alt (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length) (x : Corner) :
    Live (formula φ a.length).encode (alternate x ++ a) ↔ x = origin := by
  constructor
  · intro hit
    obtain ⟨t,c0,c2,c4,_⟩ := necessary φ _ a rfl hit
    rcases x with ⟨b,c,d⟩
    cases b
    · cases c
      · cases d
        · rfl
        · exact (Bool.false_ne_true c4.symm).elim
      · exact (Bool.false_ne_true c2).elim
    · exact (Bool.false_ne_true c0).elim
  · rintro rfl
    exact ⟨_,diagonal φ a small,List.prefix_rfl⟩

end
end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.common_rows
#print axioms BarrierRoundTrip.Static.geometry
#print axioms BarrierRoundTrip.Static.live_main
#print axioms BarrierRoundTrip.Static.live_alt
