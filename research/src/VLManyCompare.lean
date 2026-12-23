import VLManyBook
import VLManyFinal

/-!
All quantities use the same power-of-two matrix ports. On the
reference side each label has an active swap. In the experiment a
swap is available exactly when a local quadratic check fails. No
rank lower bound for one model is substituted for the other.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open PNP Replay
open Many (active peak order run panel)
variable {n q m d L : ℕ}

def passive (m n : ℕ) := 2^(3*n)-2*number m
abbrev Pad (m n : ℕ) := Fin (passive m n)
def Fits (m n : ℕ) := width m≤2^(3*n)

theorem matches_size (h : Fits m n) :
    order (Pad m n) (Raw m)=2^(3*n) ∧ 0<passive m n := by
  have e : order (Pad m n) (Raw m)=passive m n + number m * 2 := by
    unfold order Port Pad
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,tables,number]
  rw [e]
  unfold Fits width at h
  unfold passive
  omega

def ports (h : Fits m n) : Slot (3*n) ≃ Port (Pad m n) (Raw m) :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (matches_size h).1.symm)

def base (h : Fits m n) (q : ℕ) :=
  peak (ports h) (Finset.univ : Finset (Raw m)) q
def chosen (h : Fits m n) (d L q : ℕ) :=
  peak (ports h) (active (flag m d L)) q

theorem peaks (h : Fits m n) (le : 3*n+1≤q) (d L : ℕ) :
    base h q=2^(q*(2^(3*n)-number m)) ∧
    chosen h d L q=2^(q*(2^(3*n)-count m d L)) ∧
    chosen h d L q=base h q*2^(q*pass m d L) := by
  have a := (Many.computed (ports h) Finset.univ le).1
  have b := (Many.computed (ports h) (active (flag m d L)) le).1
  rw [Finset.card_univ,tables] at a
  change base h q=2^(q*(2^(3*n)-number m)) at a
  change chosen h d L q=2^(q*(2^(3*n)-count m d L)) at b
  refine ⟨a,b,?_⟩
  have bond : number m≤2^(3*n) := by
    have c : width m≤2^(3*n) := h
    unfold width at c
    omega
  have sum := partition m d L
  rw [a,b,← pow_add,← Nat.mul_add,show 2^(3*n)-count m d L =
    2^(3*n)-number m+pass m d L by omega]

def epoch (n : ℕ) := 5*(3*n)+10
def level (m : ℕ) := m*(m^2+5)+2

theorem space (m : ℕ) : Fits m (level m) := by
  let x := m*(m^2+5)
  have a : number m≤2^x := by
    unfold number x
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have z : 0<(2:ℕ)^x := by positivity
  apply le_trans _ (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide)
    (show x+5≤3*level m by unfold x level;omega))
  rw [width,pow_add];omega

theorem safe_epoch (n : ℕ) : Many.precision (2^(3*n)) (epoch n) := by
  unfold Many.precision epoch
  rw [mul_pow,← mul_assoc,← pow_mul,pow_add 2 (5*(3*n)) 10,
    Nat.mul_comm (3*n) 5,Nat.mul_comm (2^(5*(3*n))) (2^10)]
  exact Nat.mul_le_mul_right _ (by decide)

def bill (h : Fits m n) (d L : ℕ) := panel (Pad m n) (flag m d L)

theorem simultaneous (h : Fits m n) (d L : ℕ) :
    let q := epoch n
    let N := 2^(3*n)
    IsLeast {r | Width (bill h d L) r} (N+count m d L) ∧
    IsLeast {p | Pay (bill h d L) q p} (q*(N+count m d L)) ∧
    q*(N+count m d L)+q*pass m d L=q*(N+number m) ∧
    (Residue.fixed (run (ports h) Finset.univ)).total q=q*N ∧
    (Residue.fixed (run (ports h) (active (flag m d L)))).total q=q*N ∧
    chosen h d L q=base h q*2^(q*pass m d L) := by
  haveI : Nonempty (Pad m n) := ⟨⟨0,(matches_size h).2⟩⟩
  have c := Many.optimal (Pad m n) (flag m d L)
  rw [(matches_size h).1] at c
  have le : 3*n+1≤epoch n := by unfold epoch;omega
  refine ⟨c.1,c.2 _ (safe_epoch _),?_,(Many.computed (ports h) Finset.univ le).2.2.2,
    (Many.computed (ports h) (active (flag m d L)) le).2.2.2,(peaks h le d L).2.2⟩
  rw [← Nat.mul_add,Nat.add_assoc,partition]

def ratioTest (h : Fits m n) (e d L : ℕ) :=
  (chosen h d L (epoch n))^(m^e) < (base h (epoch n))^(m^e)*2^(epoch n*number m)

theorem ratio_iff (h : Fits m n) (e d L : ℕ) : ratioTest h e d L ↔ near e m d L := by
  have qpos : 0<epoch n := by unfold epoch;omega
  obtain ⟨a,_,b⟩ := peaks h (q:=epoch n) (by unfold epoch;omega) d L
  have pos : 0<base h (epoch n) := by rw [a];positivity
  rw [ratioTest,b,mul_pow,← pow_mul,Nat.mul_assoc (epoch n),close_rank,regular,not_le,tables]
  rw [Nat.mul_lt_mul_left (pow_pos pos _)]
  change (2:ℕ)^(epoch n*(pass m d L*m^e)) < 2^(epoch n*number m) ↔
    pass m d L*m^e < number m
  constructor
  · intro cmp
    by_contra! fail
    exact not_lt_of_ge (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ fail)) cmp
  · intro cmp
    exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left cmp qpos)

theorem final_ratio :
    ArithmeticTransfer.SourceTransfer ↔
    ∀ e B, ∃ m≥B, 0<m ∧ ∃ L, ratioTest (space m) e m L := by
  simp only [ratio_iff]
  exact final_criterion.1

end
end VerifierLift.Single
