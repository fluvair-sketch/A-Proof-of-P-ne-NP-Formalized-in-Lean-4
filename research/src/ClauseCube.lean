import Registers

/-! Each triple is forbidden twice, or replaced by two tautologies
with exactly the same total unary encoding length. Thus all changes
in the tables really are changes of the verifier, not of its domain. -/
namespace VerifierLift.Registers
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Count (cost cost_eq)
variable {m : ℕ}

abbrev Bits (m : ℕ) := Addr m → Parity.F

def ban (a : Addr m) : Clause :=
  [lit (x 0 (a 0)) false,lit (x 1 (a 1)) false,lit (x 2 (a 2)) false]

def skipC (u v : Var m) : Clause := [lit u true,lit u false,lit v true]

def pairC (a : Addr m) (v : Parity.F) : CNF :=
  if v = 0 then [ban a,ban a] else
    [skipC (x 0 (a 0)) (x 2 (a 2)),skipC (x 1 (a 1)) (x 2 (a 2))]

def addresses (m : ℕ) := (Finset.univ : Finset (Addr m)).toList
def form (v : Bits m) : CNF :=
  base m ++ (addresses m).flatMap fun a => pairC a (v a)
def encoded (v : Bits m) := (form v).encode

theorem form_ok (v : Bits m) : (form v).Is3CNF := by
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · exact base_ok m _ h
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp h
  unfold pairC at mem
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;>
    rcases mem with rfl|rfl <;> rfl

theorem ban_iff (a : Addr m) (w : Word) :
    Clause.eval w (ban a) = true ↔ ¬ occupies w a := by
  have three : occupies w a ↔ get w (x 0 (a 0)) = true ∧
      get w (x 1 (a 1)) = true ∧ get w (x 2 (a 2)) = true := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
    rintro ⟨h,i,j⟩ r
    fin_cases r <;> assumption
  rw [three]
  simp only [Clause.eval,ban,List.any_cons,List.any_nil,Lit.eval,lit,get]
  cases Assignment.get w (pos (x 0 (a 0))) <;>
    cases Assignment.get w (pos (x 1 (a 1))) <;>
    cases Assignment.get w (pos (x 2 (a 2))) <;> decide

theorem skip_ok (w : Word) (u v : Var m) : Clause.eval w (skipC u v) = true := by
  simp only [Clause.eval,skipC,List.any_cons,List.any_nil,Lit.eval,lit]
  cases Assignment.get w (pos u) <;> simp

theorem pair_iff (w : Word) (a : Addr m) (v : Parity.F) :
    CNF.eval w (pairC a v) = true ↔ occupies w a → v ≠ 0 := by
  by_cases h : v = 0
  · simp [pairC,h,CNF.eval_cons,ban_iff]
  · simp [pairC,h,CNF.eval_cons,skip_ok]

theorem form_iff (w : Word) (v : Bits m) :
    CNF.eval w (form v) = true ↔
      CNF.eval w (base m) = true ∧ ∀ a : Addr m, occupies w a → v a ≠ 0 := by
  simp_rw [← pair_iff]
  simp [form,CNF.eval,List.all_eq_true,addresses]

private theorem cons_len (a : Clause) (b : CNF) :
    (CNF.encode (a::b)).length = cost a + b.encode.length := by
  rw [CNF.encode_cons,List.length_append,List.length_append]
  rfl

theorem same_pair (a : Addr m) (v : Parity.F) :
    (pairC a v).encode.length = (pairC a 0).encode.length := by
  simp only [pairC,ite_true]
  split
  · rfl
  simp only [cons_len,skipC,ban,cost_eq,lit,CNF.encode_nil,List.length_nil]
  omega

theorem same_length (v : Bits m) : (encoded v).length = (encoded (0:Bits m)).length := by
  have pairAux (l : List (Addr m)) :
      (CNF.encode (l.flatMap (fun a => pairC a (v a)))).length =
      (CNF.encode (l.flatMap (fun a => pairC a 0))).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,CNF.encode_append,CNF.encode_append,
        List.length_append,List.length_append,same_pair a (v a),ih]
  rw [encoded,encoded,form,form,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,pairAux]
  rfl

theorem fits (v : Bits m) (a : Addr m) :
    (exampleWord a).length ≤ (encoded v).length := by
  have aux (l : CNF) : l.length ≤ (CNF.encode l).length := by
    induction l with
    | nil => rfl
    | cons h t ih =>
      rw [List.length_cons,cons_len,cost]
      omega
  rw [exampleWord,List.length_ofFn,var_size]
  refine le_trans ?_ (aux (form v))
  rw [form,List.length_append,number_rules]
  have h : m ≤ m*m := by
    cases m with
    | zero => rfl
    | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem addr_count (m : ℕ) : Fintype.card (Addr m) = m^3 := by
  simp [Addr,Row]

private theorem cost_max (u v w : Var m) (i j k : Bool) :
    cost [lit u i,lit v j,lit w k] ≤ 36*m+26 := by
  rw [cost_eq]
  simp only [lit]
  have := pos_bound u
  have := pos_bound v
  have := pos_bound w
  omega

theorem gate_cost (a : Rule m) : cost (clause a) ≤ 36*m+26 := by
  rcases a with ⟨r,(_|_)|i|⟨i,j⟩⟩ <;> exact cost_max _ _ _ _ _ _

theorem lengths (hm : 0 < m) (v : Bits m) : (encoded v).length ≤ 1024*m^4 := by
  have limbs : ∀ c ∈ form v, cost c ≤ 36*m+26 := by
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact gate_cost _
    obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp h
    unfold pairC at mem
    split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;>
      rcases mem with rfl|rfl <;> exact cost_max _ _ _ _ _ _
  have aux (l : CNF) (h : ∀ c ∈ l, cost c ≤ 36*m+26) :
      (CNF.encode l).length ≤ l.length * (36*m+26) := by
    induction l with
    | nil => simp
    | cons c t ih =>
      rw [cons_len,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih fun x mem => h x (List.mem_cons_of_mem _ mem)) (h c (by simp))
  have many (l : List (Addr m)) : (l.flatMap fun a => pairC a (v a)).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have fixed : (pairC a (v a)).length = 2 := by unfold pairC;split <;> rfl
      rw [List.flatMap_cons,List.length_append,fixed,ih,List.length_cons]
      omega
  refine (aux (form v) limbs).trans ?_
  rw [form,List.length_append,number_rules,many,addresses,Finset.length_toList,
    Finset.card_univ,addr_count]
  have p1 : m ≤ m^3 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
  have p2 : m*m ≤ m^3 := by rw [← sq]; exact Nat.pow_le_pow_right hm (by decide)
  calc
    _ ≤ (14*m^3)*(62*m) := Nat.mul_le_mul (by omega) (by omega)
    _ = 868*m^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end
end VerifierLift.Registers
