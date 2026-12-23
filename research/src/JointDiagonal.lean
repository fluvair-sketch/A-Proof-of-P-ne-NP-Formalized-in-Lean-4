import JointTranscript

/-! Diagonalization against all uniform oracle machines on all the chosen
ports at once. Machines keep their separate time exponents. The witness
oracle and both extensions are fixed simultaneously at each new length. -/
namespace BarrierRoundTrip.Joint
open Complexity OracleCompile ExtensionBound
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

private theorem square_bound {k : ℕ} (big : 6 ≤ k) : (k+1)*(k+1) ≤ 2^k := by
  have grow (j : ℕ) (large : 6 ≤ j) (ih : (j+1)*(j+1) ≤ 2^j) :
      (j+1+1)*(j+1+1) ≤ 2^(j+1) := by
    rw [Nat.pow_succ 2 j]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    have four : 2*2 ≤ j*j := Nat.mul_le_mul (by omega) (by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  induction big with
  | refl => decide
  | @step j large ih => exact grow j large ih

theorem gap (c d bound : ℕ) : ∃ n > bound, c*(n+1)^d < 2^n := by
  let k := bound+c+d+6
  have sq := square_bound (k:=k) (by unfold k;omega)
  have le : c + (k+1)*d ≤ (k+1)*(d+1) := by rw [Nat.mul_succ];unfold k;omega
  have space : c + (k+1)*d < 2^k := lt_of_lt_of_le (lt_of_le_of_lt le
    (Nat.mul_lt_mul_of_pos_left (by unfold k;omega) (Nat.succ_pos _))) sq
  have big : k < 2^k := Nat.lt_two_pow_self
  have next : 2^k + 1 ≤ (2:ℕ)^(k+1) := by rw [Nat.pow_succ 2 k];omega
  refine ⟨2^k,lt_of_le_of_lt (by unfold k;omega) big,?_⟩
  calc
    _ ≤ 2^c * (2^(k+1))^d :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left next d)
    _ = 2^(c+(k+1)*d) := by rw [Nat.pow_add 2 c ((k+1)*d),Nat.pow_mul]
    _ < 2^(2^k) := Nat.pow_lt_pow_right (by decide) space

private structure Stage {ι : Type} (K : ι → Type) [∀ i, Field (K i)] where
  cut : ℕ
  data : Data K

private def start (K : ι → Type) [∀ i, Field (K i)] : Stage K :=
  ⟨0,fun _ => ⟨false,fun _ => false,fun _ => indicator (fun _ => false),
    fun _ => ⟨fun j => (indicator_degree _ j).trans (by decide),fun _ => indicator_value _ _⟩⟩⟩

def guess (D : ℕ → Port K) (A : Data K) (j : Job) (n : ℕ) :=
  execute (read (D j.channel) A) j.code (j.coeff*(n+1)^j.exponent)
    (OracleCfg.init j.code.start (List.replicate n false))

private def step (D : ℕ → Port K) (task : ℕ × ℕ) (s t : Stage K) :=
  s.cut < t.cut ∧ (∀ m ≤ s.cut, t.data m = s.data m) ∧
  ∀ j : Job, j.number = task.1 → ∃ n > task.2,
    ∀ A : Data K, (∀ m ≤ t.cut, A m = t.data m) → guess D A j n ≠ (A n).bit

variable [∀ i, Fintype (K i)]

private theorem advance (D : ℕ → Port K) (task : ℕ × ℕ) (s : Stage K) :
    ∃ t, step D task s t := by
  by_cases job : ∃ j : Job, j.number=task.1
  · obtain ⟨j,num⟩ := job
    obtain ⟨n,large,tiny⟩ := gap j.coeff j.exponent (max task.2 s.cut)
    obtain ⟨b,m,Q,cost,run⟩ := transcript s.data n (D j.channel) j.code
      (j.coeff*(n+1)^j.exponent) (OracleCfg.init j.code.start (List.replicate n false))
    obtain ⟨z,P,valid,hide⟩ := hidden_word Q (lt_of_le_of_lt cost tiny)
    let slice : Slice K n := ⟨!b,z,P,valid⟩
    let B := Function.update s.data n slice
    have fresh := lt_of_le_of_lt (le_max_right _ _) large
    have prior (r : ℕ) (ne : r ≠ n) : B r = s.data r := Function.update_of_ne ne _ _
    refine ⟨⟨max n m,B⟩,lt_of_lt_of_le fresh (le_max_left _ _),
      fun r le => prior r (ne_of_lt (lt_of_le_of_lt le fresh)),fun j' eq => ?_⟩
    have same := Job.number_injective (eq.trans num.symm)
    subst j'
    refine ⟨n,lt_of_le_of_lt (le_max_left _ _) large,fun A kept => ?_⟩
    have key : A n = slice := (kept n (le_max_left _ _)).trans (Function.update_self _ _ _)
    have correct : silent s.data A n m Q := by
      refine ⟨fun r le ne => (kept r (le.trans (le_max_right _ _))).trans (prior r ne),?_⟩
      rw [key]
      exact hide
    rw [guess,run A correct,key]
    change b ≠ !b
    cases b <;> decide
  · exact ⟨⟨s.cut+1,s.data⟩,Nat.lt_succ_self _,fun _ _ => rfl,
      fun j num => (job ⟨j,num⟩).elim⟩

theorem diagonal (D : ℕ → Port K) :
    ∃ A : Data K, ∀ j : Job, ∀ d, ∃ n>d, guess D A j n ≠ (A n).bit := by
  choose next progress using advance D
  let seq : ℕ → Stage K := Nat.rec (start K) (fun j s => next (Nat.unpair j) s)
  have grows (j : ℕ) : step D (Nat.unpair j) (seq j) (seq (j+1)) :=
    progress (Nat.unpair j) (seq j)
  have big (j : ℕ) : j ≤ (seq j).cut := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (grows j).1)
  have keep (i j : ℕ) (le : i ≤ j) (m : ℕ) (fixed : m ≤ (seq i).cut) :
      m ≤ (seq j).cut ∧ (seq j).data m = (seq i).data m := by
    induction le with
    | refl => exact ⟨fixed,rfl⟩
    | @step j _ ih =>
      exact ⟨ih.1.trans (grows j).1.le,((grows j).2.1 m ih.1).trans ih.2⟩
  let A : Data K := fun m => (seq m).data m
  have frozen (j m : ℕ) (le : m ≤ (seq j).cut) : A m = (seq j).data m := by
    rcases le_total m j with early | late
    · exact (keep m j early m (big m)).2.symm
    · exact (keep j m late m le).2
  refine ⟨A,fun j d => ?_⟩
  let k := Nat.pair j.number d
  have done : step D (j.number,d) (seq k) (seq (k+1)) := by
    have h := grows k
    rw [show Nat.unpair k = (j.number,d) from Nat.unpair_pair _ _] at h
    exact h
  obtain ⟨n,large,bad⟩ := done.2.2 j rfl
  exact ⟨n,large,bad A (frozen (k+1))⟩

theorem separation (D : ℕ → Port K) :
    ∃ A : Data K, ∀ j, ¬Relative.fast (read (D j) A) (goal A) := by
  obtain ⟨A,all⟩ := diagonal D
  refine ⟨A,fun u fast => ?_⟩
  obtain ⟨r,M,c,d,win⟩ := Relative.clock fast
  let e := Fintype.equivFin M.Q
  let j : Job := ⟨u,c,d,r,Fintype.card M.Q,encode M e⟩
  obtain ⟨n,_,bad⟩ := all j 0
  apply bad
  apply Bool.eq_iff_iff.mpr
  have ok := win (List.replicate n false)
  change CorrectAt M (read (D u) A) (List.replicate n false)
    (c*((List.replicate n false).length+1)^d) ((A (List.replicate n false).length).bit=true) at ok
  rw [List.length_replicate] at ok
  exact valid_run _ e _ _ _ ok

end
end BarrierRoundTrip.Joint
#print axioms BarrierRoundTrip.Joint.diagonal
#print axioms BarrierRoundTrip.Joint.separation
