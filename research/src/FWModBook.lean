import FWModRank
import FWAngleJoint
import PNP.ArithmeticTransfer

/-! Exact cost for the two original books forces algebraic crossing.
    Each signal is read after clearing its own denominator, before
    summing different pieces. It contains no side information. -/
namespace FinalWeave.Paid
open PNP.Replay
open PNP.ArithmeticTransfer (Joint)
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

variable {E q n : ℕ} {s : Supply}
abbrev Vec (E : ℕ) := Slot E → ZMod 2

def cleared (p : Piece E) : Matrix (Slot E) (Slot E) ℤ :=
  Matrix.of fun i j => (p.clears i j).choose

theorem clears (p : Piece E) (i j : Slot E) :
    (2:ℝ)^p.height*p.matrix i j = (cleared p i j:ℝ) :=
  (p.clears i j).choose_spec

def signal {X : Square E} (b : Bill X) : Vec E →+ (Fin b.count → Vec E) where
  toFun x i := (Rank.reduce (cleared (b.parts i))).mulVec x
  map_zero' := by funext i; exact Matrix.mulVec_zero _
  map_add' x y := by funext i; exact Matrix.mulVec_add _ _ _

theorem book_cross (u : Book E) (hE : 1≤E) (prec : 4*E≤q)
    (ok : Accurate u q) (pay : u.total q = q*2^E) :
    Angle.Cross (signal u.first) (signal u.second) := by
  let J := Fin u.first.count ⊕ Fin u.second.count
  let pieces : J → Piece E := Sum.elim u.first.parts u.second.parts
  let C := fun i => (pieces i).matrix
  let b := fun i => (pieces i).height
  let w := fun i => (pieces i).width
  let Z := fun i => cleared (pieces i)
  have eq : (1 : Square E) = (∑ i, C i) + (u.first.G + u.second.G) +
      (u.first.L + u.second.L) := by
    refine (diagonal u.run).symm.trans ?_
    refine (congrArg₂ (· + ·) u.first.identity u.second.identity).trans ?_
    rw [Fintype.sum_sum_type]
    dsimp only [C,pieces,Sum.elim_inl,Sum.elim_inr]
    ac_rfl
  have cost : (∑ i,(q+b i)*w i)=q*Fintype.card (Slot E) := by
    rw [Fintype.sum_sum_type,Fintype.card_fin]
    exact pay
  obtain ⟨hp,hs⟩ := PNP.Analytic.det_window _ ok.2 (window hE prec)
  obtain ⟨f,T,good,full,read⟩ := Pick.pick q b w C _ _ Z (by omega)
    (fun i => clears (pieces i)) (fun i => (pieces i).rank_cap) ok.1 eq hp hs cost
  have cap (i : J) : (Rank.reduce (Z i)).rank≤w i :=
    (Rank.cleared_cap (C i) (b i) _ (clears (pieces i))).trans (pieces i).rank_cap
  intro x y
  let prescribed : J → Vec E := Sum.elim (fun _ => x) (fun _ => y)
  obtain ⟨z,out⟩ := Split.split_read w (fun i => Rank.reduce (Z i))
    f T good full read cap prescribed
  exact ⟨z,funext fun i => out (.inl i),funext fun j => out (.inr j)⟩

theorem joint_cross (u : Joint s n) (pos : 0<n) (prec : 4*(3*n)≤q)
    (ok : u.precise q) (pay : u.charge q≤q*2^(3*n)) :
    Angle.Cross (signal u.first) (signal u.second) :=
  book_cross u.toBook (by omega) prec ok
    (le_antisymm pay (PNP.ArithmeticTransfer.joint_lower u pos prec ok))

end
end FinalWeave.Paid
#print axioms FinalWeave.Paid.book_cross
#print axioms FinalWeave.Paid.joint_cross
