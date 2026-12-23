import VLSignalReader

/-!
A single pair of 64-dimensional histories per table, independent
of the number of controls. Only the number of terms increases with
the input box. A linear bit precision prevents modular wraparound.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Complexity BarrierRoundTrip
open Inventory (Row domain)
open Single (number pass good)
variable {m d L : ℕ}

def precision (L : ℕ) := max 24 (2*L+3)
def amount (L : ℕ) := precision L*64

theorem safe (L : ℕ) : 24≤precision L ∧ 2*Fintype.card (Row L)<2^precision L := by
  have hi : 2*L+3≤precision L := le_max_right _ _
  refine ⟨le_max_left _ _,lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hi)⟩
  rw [Raw.count_rows,Raw.entries,show 2*L+3=(L+1)*2+1 by omega,
    pow_succ' 2 ((L+1)*2),pow_mul]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  have h : 0<(2:ℕ)^(L+1) := by positivity
  exact Nat.pow_lt_pow_left (by omega) (by decide)

theorem fails_iff (p : Single.Raw m) (d L : ℕ) :
    (∃ u, Single.flag m d L p u) ↔ p∉good m d L := by
  rw [Single.good,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,not_forall,exists_prop]
  constructor
  · rintro ⟨u,h⟩;exact ⟨_,u.property,h⟩
  · rintro ⟨u,a,h⟩;exact ⟨⟨u,a⟩,h⟩

def per (d L : ℕ) (p : Single.Raw m) :=
  costs false true (precision L) (run (Single.flag m d L p))

def available (m d L : ℕ) := {v | ∃ p : Single.Raw m, v∈per d L p}

theorem measured (d L : ℕ) (p : Single.Raw m) :
    let q := precision L
    let T := VerifierLift.tensor (Single.flag m d L p)
    let k := if p∈good m d L then 0 else 1
    IsLeast {r | Width T r} (19+k) ∧
    IsLeast {a | Pay T q a} (q*(19+k)) ∧
    IsLeast (per d L p) (amount L+k) := by
  obtain ⟨hi,b⟩ := safe L
  obtain ⟨a,c,h,_⟩ := cost (Single.flag m d L p) (by omega : 7≤precision L) b
  have eq : (if ∃ u, Single.flag m d L p u then 1 else 0 : ℕ) =
      if p∈good m d L then 0 else 1 := by
    by_cases g : p∈good m d L
    · rw [ite_eq_right (mt (fails_iff p d L).mp (not_not.mpr g)),ite_eq_left g]
    · rw [ite_eq_left ((fails_iff p d L).mpr g),ite_eq_right g]
  rw [eq] at a c
  have g := h true
  rw [eq] at g
  exact ⟨a,c,g⟩

theorem empty_book (d L : ℕ) (p : Single.Raw m) :
    let t := run (Single.flag m d L p)
    Accurate (Residue.fixed t) (precision L) ∧
    (Residue.fixed t).total (precision L)=amount L ∧
    (∀ u : Book 6, Accurate u (precision L) → amount L ≤ u.total (precision L)) := by
  obtain ⟨a,_,_,e,_⟩ := (Residue.fixed_spec (run (Single.flag m d L p))).2.2.2.2.2 (precision L)
  have h := (safe L).1
  exact ⟨a,e,fun u ok => Window.total _ (by omega) ok⟩

theorem min_table (d L : ℕ) (pos : 0<m) :
    IsLeast (available m d L) (amount L+if pass m d L=0 then 1 else 0) := by
  by_cases h : pass m d L=0
  · have none (p : Single.Raw m) : p∉good m d L := fun a =>
      not_lt_of_ge h.le (Finset.card_pos.mpr ⟨_,a⟩)
    have val (p : Single.Raw m) : IsLeast (per d L p) (amount L+1) := by
      have t := (measured d L p).2.2
      rwa [ite_eq_right (none p)] at t
    let a : Single.Raw m := (fun _ _ => ⟨0,pos⟩,fun _ => ⟨0,pos⟩)
    rw [ite_eq_left h]
    exact ⟨⟨_,(val a).1⟩,fun _ e => by obtain ⟨p,t⟩ := e;exact (val p).2 t⟩
  · obtain ⟨p,mem⟩ := Finset.card_pos.mp (show 0<(good m d L).card from Nat.pos_of_ne_zero h)
    rw [ite_eq_right h,add_zero]
    have t := (measured d L p).2.2
    rw [ite_eq_left mem,add_zero] at t
    refine ⟨⟨p,t.1⟩,?_⟩
    rintro _ ⟨a,v,g,rfl⟩
    exact (empty_book d L a).2.2 v g.2.1

def jump (m d L : ℕ) := IsLeast (available m d L) (amount L+1)

theorem exact_step (pos : 0<m) (d L : ℕ) :
    jump m d L ↔ pass m d L=0 := by
  have v := min_table d L pos
  by_cases eq : pass m d L=0
  · rw [ite_eq_left eq] at v
    exact iff_of_true v eq
  · rw [ite_eq_right eq,add_zero] at v
    exact iff_of_false (fun h => Nat.succ_ne_self _ (IsLeast.unique h v)) eq

theorem transfer :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ m≥2, ∃ L, jump m m L) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, jump m m L) := by
  have eq (m : ℕ) (b : 2≤m) : (∃ L, Raw.rise m m L) ↔ ∃ L, jump m m L :=
    exists_congr fun L => (Raw.jump b m L).1.trans (exact_step (by omega : 0<m) m L).symm
  refine ⟨Raw.endpoint.1.trans ?_,Raw.endpoint.2.1.trans ?_⟩
  · exact forall_congr' fun m => forall_congr' fun b => eq m b
  · apply forall_congr'
    intro B
    constructor
    · rintro ⟨m,a,b,h⟩;exact ⟨m,a,b,(eq m b).mp h⟩
    · rintro ⟨m,a,b,h⟩;exact ⟨m,a,b,(eq m b).mpr h⟩

theorem each (h : pass m d L=0) (p : Single.Raw m) :
    IsLeast (per d L p) (amount L+1) := by
  have no : p∉good m d L := fun a => not_lt_of_ge h.le (Finset.card_pos.mpr ⟨_,a⟩)
  have y := (measured d L p).2.2
  rwa [ite_eq_right no] at y

theorem example_three (d L : ℕ) (len : L=14)
    (finiteCheck : Relabel.Screen (m:=3) (by decide) d L) :
    IsLeast (available 3 d L) 1985 ∧
    ∀ p : Single.Raw 3, IsLeast (per d L p) 1985 ∧
      (Residue.fixed (run (Single.flag 3 d L p))).total (precision L)=1984 := by
  have h := (Relabel.ternary finiteCheck len.ge).1
  have e : amount L=1984 := by rw [len];rfl
  have b := min_table d L (by decide : 0<3)
  rw [ite_eq_left h,e] at b
  refine ⟨b,fun p => ?_⟩
  have y := each h p
  rw [e] at y
  exact ⟨y,(empty_book d L p).2.1.trans e⟩

end
end VerifierLift.Signal
