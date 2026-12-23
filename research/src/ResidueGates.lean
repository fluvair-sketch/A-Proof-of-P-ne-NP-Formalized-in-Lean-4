import ResidueOracle
import Complexitylib.Circuits.Smolensky.Internal.Gates
import Complexitylib.Circuits.XOR

/-! Realize precisely the two closing rules as unbounded OR and MOD3
gates. Reindex once, bijectively. In particular a certificate is
not duplicated by a verifier's unused bit choices. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}
open Smolensky
variable {N L d : ℕ}

variable {ι : Type*} {s : Finset ι} {m : ℕ}

theorem card_truth (g : Fin m → Bool) :
    Fin.countP g = (univ.filter fun i => g i=true).card := by
  have e : Fin.countP g=∑ i, (g i).toNat := by
    induction m with
    | zero => simp
    | succ n ih => rw [Fin.countP_succ,Fin.sum_univ_succ,ih]
  rw [e,card_filter]
  exact sum_congr rfl fun i _ => by cases g i <;> rfl

theorem parity (g : Fin m → Bool) :
    Schnorr.xorBool m g = decide (Fin.countP g%2=1) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Fin.countP_succ,Schnorr.xorBool,ih]
    change (g 0).xor (decide (Fin.countP (fun i : Fin n => g i.succ)%2=1))=_
    generalize Fin.countP (fun i : Fin n => g i.succ)=c
    cases g 0 <;> by_cases h : c%2=1 <;> simp [h] <;> omega

def order (s : Finset ι) : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp)).symm

theorem counted_all (e : Fin m ≃ ↥s) (g : ι → Bool) :
    Fin.countP (fun i => g (e i)) = (s.filter fun a => g a=true).card := by
  rw [card_truth]
  apply card_bij (fun i _ => (e i).val)
  · exact fun i t => mem_filter.mpr ⟨(e i).property,(mem_filter.mp t).2⟩
  · exact fun i _ j _ h => e.injective (Subtype.ext h)
  intro v t
  obtain ⟨r,k⟩ := mem_filter.mp t
  let i := e.symm ⟨v,r⟩
  have a : (e i).val=v := by simp [i]
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [a];exact k⟩,a⟩

def tests (D : Spec) (x : W) := choices D.lo D.hi x
def label (D : Spec) (x : W) (i : Fin (tests D x).card) := (order (tests D x) i).val
def row (D : Spec) (x : W) (i : Fin (tests D x).card) :=
  D.pre.val (pair x (label D x i))
def columns (A : BooleanOracle) (D : Spec) (x : W) (i : Fin (tests D x).card) :=
  test D.verifier A (row D x i)

theorem valid (D : Spec) (x : W) (i : Fin (tests D x).card) :
    OracleControl.time D.verifier (row D x i).length≤size D x :=
  OracleControl.ceiling (choose.mp (order (tests D x) i).property).2

theorem counted_columns (A : BooleanOracle) (D : Spec) (x : W) :
    Fin.countP (columns A D x)=score A D x := by
  let g := fun v => test D.verifier A (D.pre.val (pair x v))
  have t (p : W → Prop) (d : DecidablePred p) :
      (@Finset.filter W p d (tests D x)).card=total D.lo D.hi x p := by
    rw [Subsingleton.elim d (fun v => Classical.propDecidable (p v))];rfl
  exact (counted_all (order _) g).trans (t _ _)

def op : Bool → AndOrModOp
  | false => .andOr .or
  | true => .mod

theorem gate (A : BooleanOracle) (D : Spec) (x : W) (b : Bool) :
    (op b).eval 3 _ (columns A D x)=answer A D b x := by
  rw [answer,←counted_columns]
  cases b
  · apply Bool.eq_iff_iff.mpr
    rw [op,AndOrModOp.eval,or_eval_eq_true_iff,decide_eq_true_eq,opcode,ite_eq_right (by decide),
      Nat.mod_zero,card_truth,←Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty]
    simp
  rfl

end
end KnotRoundTrip.Next.Residue
