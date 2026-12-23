import Separate

/-!
# A fixed P lookup separating the very same two families

At prefix length j the first sign of clause j in the formula is stored
at absolute offset 3*j*j + 11*j. No solution or private address is an
argument of the test. It is not a fixed finite prefix summary.
-/
namespace Lookup
open PNP LivePairs LiveFork FixedTests OnePoint Complexity Complexity.SAT
open PNP.PrefixLanguage (Word)
open ForcedWord
open scoped Classical
noncomputable section

def offset (a n : ℕ) := 6*a*n + 3*n*n + 11*n

theorem size (i : ℕ) (b : Bool) : ((pin i b).encode ++ [true,false]).length = 6*i+14 := by
  simp only [List.length_append,Clause.length_encode,pin,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,List.length_cons,List.length_nil]
  omega

theorem read_at (a : ℕ) (s : Word) (j : ℕ) (hj : j < (s++[true]).length) :
    (CNF.encode (clauses a s))[offset a j]? = (s++[true])[j]? := by
  induction s generalizing a j with
  | nil =>
    have z : j=0 := by simp at hj;omega
    subst j
    simp [offset,clauses,CNF.encode_cons,pin,Clause.encode_cons,Lit.encodeRaw]
  | cons b s ih =>
    cases j with
    | zero => simp [offset,clauses,CNF.encode_cons,pin,Clause.encode_cons,Lit.encodeRaw]
    | succ j =>
      have lt : j < (s++[true]).length := by simpa only [List.cons_append,List.length_cons,Nat.succ_lt_succ_iff] using hj
      have formula : offset a (j+1) = offset (a+1) j + (6*a+14) := by unfold offset;ring
      rw [clauses,CNF.encode_cons,List.getElem?_append_right (by
        rw [size,formula];omega),size]
      have eq : offset a (j+1) - (6*a+14) = offset (a+1) j := by
        rw [formula]
        exact Nat.add_sub_cancel _ _
      rw [eq,ih _ _ lt,List.cons_append,List.getElem?_cons_succ]

def test : Language := {w | ((pairFst w)[offset 0 (pairSnd w).length]?).getD false = true}

theorem poly : test ∈ P := by
  have n := UnaryFn.length pairSnd_mem_FP
  have num := (((UnaryFn.const 3).mul n).mul n).add ((UnaryFn.const 11).mul n)
  apply FPPred.mem_P
  exact FPPred.getBit pairFst_mem_FP (num.of_eq fun w => by simp [offset])

theorem reads (s p : Word) (b : Bool) (h : Forced (board s,p) b) :
    pair (board s) p ∈ test ↔ b = true := by
  have hit := (h.2 b).mpr rfl
  obtain ⟨w,hw,pref⟩ := hit
  have one : p ++ [b] <+: w := pref
  have two := only s w hw
  have bound : p.length < (s++[true]).length := by
    by_contra neg
    have sub : s++[true] <+: p := by
      have pp : p <+: w := (List.prefix_append p [b]).trans one
      rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take.mp pp, List.take_take,
        min_eq_left (le_of_not_gt neg)]
      exact List.prefix_iff_eq_take.mp two
    have len := ((List.prefix_append p [b]).trans one).length_le.trans (ThreeSAT.witness_length_le _ _ hw)
    have sat : CNF.eval p (clauses 0 s) = true := (eval_clauses _ _ _).mpr (by simpa using sub)
    exact h.1 ⟨⟨clauses 0 s,rfl,len,sat⟩,(truth s).2⟩
  obtain ⟨t,eq⟩ := one
  have a : w[p.length]? = some b := by
    rw [← eq,List.append_assoc,List.getElem?_append_right le_rfl];simp
  have z : (s++[true])[p.length]? = some b := by
    obtain ⟨t',eq'⟩ := two
    rw [← eq',List.getElem?_append_left bound] at a
    exact a
  change ((pairFst _)[offset 0 (pairSnd _).length]?).getD false = true ↔ _
  rw [pairFst_pair,pairSnd_pair,board,read_at 0 s p.length bound,z]
  rfl

/-- A single P cylinder separates the two constrained families. Hence the
unconditional common point in the separate product cannot be lifted. -/
theorem no_lift : ¬ ∃ z, z ∈ OnePoint.side (Separate.side true) ∧
    z ∈ OnePoint.side (Separate.side false) := by
  apply Exchange.marker (P:=Separate.side true) (N:=Separate.side false) ⟨test,poly⟩
  · rintro ⟨x,p⟩ ⟨h,a,eq⟩
    change x = board a at eq
    subst x
    exact (reads _ _ _ h).mpr rfl
  · rintro ⟨x,p⟩ ⟨h,a,eq⟩
    change x = board a at eq
    subst x
    exact fun hit => Bool.false_ne_true ((reads _ _ _ h).mp hit)
end
end Lookup
