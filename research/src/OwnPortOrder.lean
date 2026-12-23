import OwnPortAccess

/-! At full information capacity the order is compulsory. A single
raw read could save at most one index from the shared continuation,
while a remaining context bit would have to account for at least two. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.CircuitCode
open PNP.Replay
open Needle (Bits)
open scoped Classical
noncomputable section

namespace Board
variable {E h r : ℕ} (b : Board E)

def arm (S : Finset (Slot E)) (f : Bits → Bool) (a : Bool) :=
  S.filter (fun i => f (b.codes i).encode=a)

def Balanced (S : Finset (Slot E)) : {r h : ℕ} → Dialogue Bool r h → Prop
  | _,h,.stop _ => h=0
  | _,h,.read _ _ => h=0
  | r,_,@Dialogue.ask _ _ k f next =>
    ∀ a, (b.arm S f a).card=2^k*(r+1) ∧ Balanced (b.arm S f a) (next a)

theorem arms (S : Finset (Slot E)) (f : Bits → Bool) :
    (b.arm S f true).card+(b.arm S f false).card=S.card := by
  unfold arm
  simp only [←Bool.not_eq_true]
  exact Finset.card_filter_add_card_filter_not ..

private theorem read_limit {m : ℕ} (big : m=2^h*(r+1+1))
    (low : m≤2^h*(r+1)+1) : h=0 := by
  rw [Nat.mul_succ] at big
  by_contra nonzero
  have := Nat.one_lt_two_pow nonzero
  omega

theorem order (S : Finset (Slot E)) (p : Dialogue Bool r h)
    (full : S.card=2^h*(r+1))
    (ok : ∀ i∈S, p.call (b.codes i).encode=b.row i) :
    b.Balanced S p := by
  induction p generalizing S with
  | @stop r h ans =>
    have small : S.card≤1 := Finset.card_le_one.mpr fun i a j c =>
      b.distinct ((show ans=b.row i from ok i a).symm.trans (ok j c))
    change h=0
    by_contra ne
    have pos := Nat.one_lt_two_pow ne
    exact small.not_gt (lt_of_lt_of_le pos ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_eq full.symm))
  | @read r h k next ih =>
    apply read_limit full
    let A := S.filter (fun i => b.site i≠k)
    have hi : A.card≤2^h*(r+1) := by
      have want := Dialogue.capacity b (by simp) (next b.base[k]?) A
      rw [Fintype.card_bool] at want
      apply want
      intro i m
      obtain ⟨m,ne⟩ := Finset.mem_filter.mp m
      have o := ok i m
      rw [Dialogue.call,Dialogue.run,(b.single i).2.2.2 k (Ne.symm ne)] at o
      exact o
    have rest : (S.filter (fun i => ¬ b.site i≠k)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact b.sites ((not_not.mp (Finset.mem_filter.mp hi).2).trans
        (not_not.mp (Finset.mem_filter.mp hj).2).symm)
    rw [←Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i => b.site i≠k)]
    exact Nat.add_le_add hi rest
  | @ask r h ctx next ih =>
    have tail (a : Bool) (i : Slot E) (hi : i∈b.arm S ctx a) :
        (next a).call (b.codes i).encode=b.row i := by
      obtain ⟨m,eq⟩ := Finset.mem_filter.mp hi
      rw [←eq]
      exact ok i m
    have upper (a : Bool) : (b.arm S ctx a).card≤2^h*(r+1) := by
      simpa only [Fintype.card_bool] using
        Dialogue.capacity b (by simp) (next a) (b.arm S ctx a) (tail a)
    have sum := b.arms S ctx
    rw [pow_succ',Nat.mul_assoc] at full
    have size (a : Bool) : (b.arm S ctx a).card=2^h*(r+1) := by
      have u := upper true
      have v := upper false
      cases a <;> omega
    exact fun a => ⟨size a,ih a _ (size a) (tail a)⟩

theorem forced_order {Q : Bits → Bits → Bool} {p : Dialogue Bool r h}
    (hit : b.solves Q p) (full : 2^E=2^h*(r+1)) : b.Balanced Finset.univ p :=
  b.order Finset.univ p (by simpa only [Finset.card_univ,Slot,Fintype.card_fin] using full)
    (fun _ _ => hit.2 _)

end Board
end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.Board.order
#print axioms CoastlineQ.Own.Port.Board.forced_order
