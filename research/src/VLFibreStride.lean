import VLFibreForms
import VLFibreInterval

/-!
For even n≥42, a read of the formula at stride 14 cannot realize the
alternating target. Every long clause completely inside the window
would contribute 28 consecutive ones. The short clauses together
have length at most 378. At most two boundary clauses remain.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT Finset
open Source (Word)
open VerifierLift.Count (cost)

def chunk (c : Clause) := c.encode ++ [true,false]

theorem chunk_cost (c : Clause) : (chunk c).length = cost c := by
  rw [chunk,List.length_append];rfl

theorem chunks (φ : CNF) : (φ.map chunk).flatten = φ.encode := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [List.map_cons,List.flatten_cons,ih]
    rfl

theorem run_of_literal (l : Lit) (h : 14 ≤ l.var) (c : Clause) (mem : l ∈ c) (b : Word) :
    longBlock (Clause.encode c ++ b) := by
  induction c with
  | nil => contradiction
  | cons a c ih =>
    rw [Clause.encode_cons',List.append_assoc]
    rcases List.mem_cons.mp mem with e|rest
    · subst a
      have times : List.replicate (2*l.var) true =
          ones28 ++ List.replicate (2*l.var-28) true := by
        unfold ones28
        rw [← List.replicate_add,Nat.add_sub_of_le (by omega)]
      refine ⟨[l.sign,l.sign],
        List.replicate (2*l.var-28) true ++ [false,true] ++ (Clause.encode c ++ b),?_⟩
      simp only [times,List.append_assoc]
    · obtain ⟨u,v,e⟩ := ih rest
      exact ⟨_,v,by rw [e];exact (List.append_assoc _ _ _).symm⟩

theorem long (i : ℕ) (j : Fin 3) (large : 40 < (chunk (piece i j)).length) :
    longBlock (chunk (piece i j)) := by
  have le : 14 ≤ (key i).var := by
    have h := piece_cost i j
    rw [chunk_cost] at large
    change 14 ≤ i
    omega
  exact run_of_literal (key i) le _ (by fin_cases j <;> simp [piece]) _

def shortLen (i : ℕ) := if 14+2*i ≤ 40 then 14+2*i else 0

theorem total_short (n : ℕ) : ∑ i : Fin n, shortLen i.val ≤ 378 := by
  have le : (∑ i ∈ Finset.range n, shortLen i) ≤ ∑ i ∈ Finset.range 14, shortLen i := by
    by_cases h : n ≤ 14
    · exact sum_le_sum_of_subset (range_mono h)
    · have eq := sum_subset (range_mono (le_of_not_ge h))
        (f:=shortLen) (by
          intro i _ ne
          have ge : 14 ≤ i := le_of_not_gt (mt mem_range.mpr ne)
          rw [shortLen,ite_eq_right (by omega : ¬14+2*i ≤ 40)])
      exact eq.ge
  rw [Fin.sum_univ_eq_sum_range shortLen]
  exact le.trans (by decide +kernel)

private theorem sum_chunks {n : ℕ} (f : Fin n → Clause) :
    ((List.map chunk (List.ofFn f)).map portion).sum = ∑ i, portion (chunk (f i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.map_cons,List.sum_cons,ih,Fin.sum_univ_succ]

variable {m : ℕ}

theorem portion_total (p : Order m) (d : Digits m) :
    (((form p d).map chunk).map portion).sum ≤ 378 := by
  have each (i : Fin (m+1)) : portion (chunk (block d i)) = shortLen i.val := by
    have e : (chunk (block d i)).length = 14+2*i.val :=
      (chunk_cost _).trans (piece_cost i.val _)
    rw [portion,e,shortLen]
  rw [form,sum_chunks]
  simp_rw [each]
  exact (Equiv.sum_comp p (fun i => shortLen i.val)).trans_le (total_short _)

theorem impossible (big : 41 ≤ m) (odd : m%2=1) (p : Order m) (d : Digits m) (k : ℕ) :
    ¬fixed m (Control.read (word p d) k) := by
  intro ok
  have length : m+1 ≤ (word p d).length := by rw [size,len];omega
  obtain ⟨bound,clear⟩ := allowed_window length odd k ok
  let pieces := (form p d).map chunk
  have eq : pieces.flatten = word p d := chunks _
  have limit (u) (hu : u ∈ pieces) : u.length ≤ 2*m+14 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,rfl⟩ := (blocks _ _ _).mp hc
    rw [chunk_cost,block,piece_cost]
    omega
  have rule (u) (hu : u ∈ pieces) : 40 < u.length → longBlock u := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,rfl⟩ := (blocks _ _ _).mp hc
    exact long _ _
  have cut := interval _ pieces limit rule (14*k) (14*k+14*m+1)
    (by rw [eq];exact bound) (by rw [eq];exact clear)
  have portion : (pieces.map portion).sum ≤ 378 := portion_total p d
  split at cut <;> omega

theorem never_guessed (big : 41 ≤ m) (odd : m%2=1) (p : Order m) (d : Digits m) :
    word p d ∉ Control.easy := by
  intro win
  have pat := ((source p d).2 _).mp win
  exact impossible big odd p d (Control.cursor _) pat.2

end
end VerifierLift.Fibre
