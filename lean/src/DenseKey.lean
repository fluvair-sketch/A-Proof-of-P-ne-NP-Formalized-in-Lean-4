import DenseMass

/-! The catalog label decides every extension test across a whole
clause boundary, even for clauses of unbounded length. It is only
an information bound, with unrestricted local work. -/
namespace KnotRoundTrip.Next.Dense.Inventory
open Complexity Complexity.SAT BarrierRoundTrip Finset
open VerifierLift.Count (Token literal catalog)
open scoped Classical
noncomputable section

def normal (φ : CNF) := φ.toFinset.image (fun c => c.toFinset)

theorem atom_bound (c : Clause) : rowCost c.toFinset≤c.encode.length := by
  induction c with
  | nil => simp [rowCost]
  | cons l c ih =>
    rw [Clause.encode_cons,List.toFinset_cons,List.length_append,List.length_append,
      doubleBits_length,Lit.encodeRaw_length]
    unfold rowCost at *
    by_cases e : l∈c.toFinset
    · rw [insert_eq_of_mem e];omega
    rw [sum_insert e,toll]
    omega

theorem total_bound (φ : CNF) : ∑ c∈normal φ, rowCost c ≤ φ.encode.length := by
  induction φ with
  | nil => simp [normal]
  | cons c φ ih =>
    have e : normal (c::φ)=insert c.toFinset (normal φ) := by
      rw [normal,List.toFinset_cons,image_insert];rfl
    rw [e,CNF.encode_cons,List.length_append,List.length_append]
    have h := atom_bound c
    by_cases a : c.toFinset∈normal φ
    · rw [insert_eq_of_mem a];omega
    rw [sum_insert a];omega

theorem member {L : ℕ} {φ : CNF} (le : φ.encode.length≤L) : normal φ∈profiles L := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(total_bound _).trans le⟩
  intro c h
  obtain ⟨v,m,rfl⟩ := mem_image.mp h
  refine mem_powerset.mpr ?_
  intro l t
  have p := (((Clause.var_le_maxVar (List.mem_toFinset.mp t)).trans
    (CNF.clause_maxVar_le_maxVar (List.mem_toFinset.mp m))).trans
      (CNF.maxVar_le_encode_length _)).trans le
  exact mem_image.mpr ⟨(⟨l.var,Nat.lt_succ_of_le p⟩,l.sign),mem_univ _,rfl⟩

theorem same_eval (φ : CNF) (a : TotalAssignment) :
    CNF.evalTotal a φ=true ↔
      ∀ c∈normal φ, ∃ l∈c, Lit.evalTotal a l=true := by
  rw [CNF.evalTotal,List.all_eq_true]
  constructor
  · intro h c p
    obtain ⟨v,m,rfl⟩ := mem_image.mp p
    simpa only [Clause.evalTotal,List.any_eq_true,List.mem_toFinset] using h v (List.mem_toFinset.mp m)
  intro h c p
  have q := h c.toFinset (mem_image.mpr ⟨c,List.mem_toFinset.mpr p,rfl⟩)
  simpa only [Clause.evalTotal,List.any_eq_true,List.mem_toFinset] using q

theorem equivalent {φ ψ : CNF} (e : normal φ=normal ψ) (r : CNF) :
    CNF.encode (φ++r)∈SAT.language ↔ CNF.encode (ψ++r)∈SAT.language := by
  have truth (a : CNF) : a.encode∈SAT.language ↔ a.FunctionSatisfiable := by
    rw [←CNF.satisfiable_iff_functionSatisfiable_internal]
    refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
    rintro ⟨b,q,h⟩
    exact (CNF.encode_injective q).symm ▸ h
  rw [truth,truth]
  unfold CNF.FunctionSatisfiable
  refine exists_congr fun a => ?_
  rw [Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    same_eval φ,same_eval ψ,e]

theorem inject {k : ℕ} : Function.Injective (fun u : Table k => normal (half u)) := by
  intro u v h
  have e : raw u v∈SAT.language ↔ raw v v∈SAT.language :=
    equivalent h (center k ++ half (neg v))
  rw [unequal,unequal] at e
  exact Classical.byContradiction (fun n => e.mp n rfl)

theorem complete (L : ℕ) (h : 16≤L) :
    ∃ b : ℕ, b*Nat.log 2 L≤56*L ∧ (profiles L).card≤2^b := by
  let m := Nat.log 2 L/4
  have low : 4≤Nat.log 2 L := Nat.le_log_of_pow_le (by decide : 1<2) h
  have pos : 0<m := by unfold m;omega
  have size : m*2^(2*m)≤L := by
    calc
      _ ≤ 2^m*2^(2*m) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ 2^Nat.log 2 L := by
        rw [←pow_add];apply Nat.pow_le_pow_right (by decide);unfold m;omega
      _ ≤ L := Nat.pow_log_le_self 2 (by omega)
  let r := L/m+1
  have big : 2^(2*m)≤r :=
    (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact size) |>.trans (Nat.le_succ _)
  have l : L≤m*r := by
    rw [show m*r=m*(L/m)+m by unfold r;ring]
    have u := Nat.mod_add_div L m
    have t := Nat.mod_lt L pos
    omega
  have small : m≤L := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans size
  have lim : r*m≤2*L := by
    have q := Nat.div_mul_le_self L m
    unfold r;rw [Nat.succ_mul];omega
  have q : Nat.log 2 L≤7*m := by unfold m;omega
  exact ⟨4*r,(Nat.mul_le_mul_left (4*r) q).trans (by nlinarith),bound pos l big⟩

end
end KnotRoundTrip.Next.Dense.Inventory
