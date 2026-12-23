import PublicFamily

/-!
Adaptive comparison on the SAME actual formula family. Each candidate
query gets the entire corresponding permutation slice. Each public
branch may inspect any one Boolean function of the source, even one
which is not efficiently computable. Only negative candidate answers
need to be followed to bound the possible successes.
-/
namespace VerifierLift.Public
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open DefectTensor (Axis)
variable {n q : ℕ} {Y : Type}

inductive Tree (Y : Type) where
  | out (v : Y)
  | read (bit : Word → Bool) (lo hi : Tree Y)
  | ask (w : Word) (no yes : Tree Y)

def Tree.run (x : Word) : Tree Y → Y
  | .out v => v
  | .read bit l r => if bit x then run x r else run x l
  | .ask w a b => if ThreeSAT.Witness x w then run x b else run x a

/-- Budgets only on the branches before the first marked slice.
This is no larger than the usual worst-case resource count. -/
def Tree.publicBits : Tree Y → ℕ
  | .out _ => 0
  | .read _ l r => max l.publicBits r.publicBits + 1
  | .ask _ no _ => no.publicBits

def Tree.probes : Tree Y → ℕ
  | .out _ => 0
  | .read _ l r => max l.probes r.probes
  | .ask _ no _ => no.probes + 1

def Tree.cover (n : ℕ) : Tree Word → Finset (Axis n)
  | .out w => {decode n w}
  | .read _ l r => l.cover n ∪ r.cover n
  | .ask w no _ => insert (decode n w) (no.cover n)

theorem unique_hit {w : Word} {s : Axis n} (h : ThreeSAT.Witness (source true s) w) :
    decode n w = s := ((witness _ _ _).mp h).2.2.2

theorem covered (s : Axis n) (t : Tree Word) :
    ThreeSAT.Witness (source true s) (t.run (source true s)) → s ∈ t.cover n := by
  induction t with
  | out v =>
    intro hv
    exact Finset.mem_singleton.mpr (unique_hit hv).symm
  | read g l r hl hr =>
    rw [Tree.run,Tree.cover]
    split
    · exact fun h => Finset.mem_union.mpr (Or.inr (hr h))
    · exact fun h => Finset.mem_union.mpr (Or.inl (hl h))
  | ask w a b ha _ =>
    rw [Tree.run,Tree.cover]
    split
    · next h => exact fun _ => Finset.mem_insert.mpr (Or.inl (unique_hit h).symm)
    · exact fun h => Finset.mem_insert.mpr (Or.inr (ha h))

private theorem mono {b c t u : ℕ} (hb : b ≤ c) (ht : t ≤ u) :
    2^b * (t+1) ≤ 2^c * (u+1) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) (Nat.succ_le_succ ht)

theorem cover_bound (n : ℕ) (t : Tree Word) :
    (t.cover n).card ≤ 2^t.publicBits * (t.probes+1) := by
  induction t with
  | out w => simp [Tree.cover,Tree.publicBits,Tree.probes]
  | read g l r hl hr =>
    rw [Tree.cover,Tree.publicBits,Tree.probes,pow_succ,mul_comm _ 2,mul_assoc,two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (hl.trans (mono (le_max_left _ _) (le_max_left _ _)))
      (hr.trans (mono (le_max_right _ _) (le_max_right _ _))))
  | ask w a b ha _ =>
    rw [Tree.cover,Tree.publicBits,Tree.probes,mul_add _ _ 1,mul_one]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add ha (Nat.one_le_pow _ _ (by decide)))

def wins (n : ℕ) (t : Tree Word) : Finset (Axis n) :=
  Finset.univ.filter fun s => ThreeSAT.Witness (source true s) (t.run (source true s))

/-- Deterministic success on a uniform positive source, before taking
expectations over any coins. -/
theorem successes (n : ℕ) (t : Tree Word) :
    (wins n t).card ≤ 2^t.publicBits * (t.probes+1) :=
  (Finset.card_le_card (show wins n t ⊆ t.cover n from
    fun s h => covered s t (Finset.mem_filter.mp h).2)).trans (cover_bound _ _)

def preservesAt (q : ℕ) (x w : Word) :=
  ∃ k, IsLeast {j | Pay (Source.allSlices x) q j} k ∧
    IsLeast {j | Pay (tensor (fun _ : Unit => ThreeSAT.Witness x w)) q j} k

theorem good_iff (hq : 15 ≤ q) (s : Axis n) (w : Word) :
    preservesAt q (source true s) w ↔ ThreeSAT.Witness (source true s) w := by
  let x := source true s
  have e : x ∈ ThreeSAT.language := (sat _ _).mpr rfl
  have h := exact_price (Source.verify x) hq
  rw [Source.value,ite_eq_left e] at h
  have k := exact_price (fun _ : Unit => ThreeSAT.Witness x w) hq
  have val := Source.selected_value (fun _ => w) x
  rw [val] at k
  constructor
  · rintro ⟨z,u,v⟩
    by_contra fail
    have eq := (h.unique u).trans (v.unique k)
    rw [ite_eq_right fail] at eq
    omega
  · intro yes
    rw [ite_eq_left yes] at k
    exact ⟨_,h,k⟩

theorem tradeoff (hq : 15 ≤ q) (t : Tree Word)
    (all : ∀ s : Axis n, preservesAt q (source true s) (t.run (source true s))) :
    2^n ≤ 2^t.publicBits * (t.probes+1) := by
  have full : wins n t = Finset.univ := by
    ext s
    exact (Finset.mem_filter).trans
      ⟨And.left,fun h => ⟨h,(good_iff hq s _).mp (all s)⟩⟩
  have h := successes n t
  rw [full,Finset.card_univ,DefectTensor.axis_size] at h
  exact h

/-- For pure slice decision, even the last possible address needs a
query. A positive hit determines at most one pattern. -/
def Tree.noneSeen : Tree Y → Y
  | .out v => v
  | .read _ l _ => l.noneSeen
  | .ask _ a _ => a.noneSeen

def Tree.tried (n : ℕ) : Tree Y → Finset (Axis n)
  | .out _ => ∅
  | .read _ l _ => l.tried n
  | .ask w a _ => insert (decode n w) (a.tried n)

theorem tried_le (n : ℕ) (t : Tree Y) : (t.tried n).card ≤ t.probes := by
  induction t with
  | out _ => simp [Tree.tried,Tree.probes]
  | read _ _ _ hl _ => exact hl.trans (le_max_left _ _)
  | ask _ a _ ha _ => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ha)

theorem missed (s : Axis n) (t : Tree Y) (pure : t.publicBits = 0) (absent : s ∉ t.tried n) :
    t.run (source true s) = t.noneSeen := by
  induction t with
  | out _ => rfl
  | read _ _ _ _ _ => simp [Tree.publicBits] at pure
  | ask w a _ ha _ =>
    have ne : s ≠ decode n w ∧ s ∉ a.tried n := by
      simpa only [Tree.tried,Finset.mem_insert,not_or] using absent
    have bad : ¬ ThreeSAT.Witness (source true s) w :=
      fun h => ne.1 (unique_hit h).symm
    rw [Tree.run,ite_eq_right bad]
    exact ha pure ne.2

theorem negative (s : Axis n) (t : Tree Y) (pure : t.publicBits = 0) :
    t.run (source false s) = t.noneSeen := by
  induction t with
  | out _ => rfl
  | read _ _ _ _ _ => simp [Tree.publicBits] at pure
  | ask w a _ ha _ =>
    have bad : ¬ ThreeSAT.Witness (source false s) w := by simp [witness]
    rw [Tree.run,ite_eq_right bad]
    exact ha pure

theorem price_queries (hq : 15 ≤ q) (t : Tree Bool) (pure : t.publicBits = 0)
    (correct : ∀ (s : Axis n) (p : Bool),
      t.run (source p s) = true ↔ source p s ∈ Source.expensive q) :
    2^n ≤ t.probes := by
  have full : t.tried n = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro s
    by_contra bad
    have ht := correct s true
    have hf := correct s false
    rw [Source.threshold hq,sat,missed s _ pure bad] at ht
    rw [Source.threshold hq,sat,negative s _ pure] at hf
    exact Bool.false_ne_true (hf.mp (ht.mpr rfl))
  have h := tried_le n t
  rw [full,Finset.card_univ,DefectTensor.axis_size] at h
  exact h

end
end VerifierLift.Public
