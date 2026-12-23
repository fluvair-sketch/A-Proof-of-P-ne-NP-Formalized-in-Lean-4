import VLAnchorRank

/-! Searching only a polynomial list of public anchors. The bound on the
number of attempts may be any unary FP function, and it need only be
valid on positive original inputs of sufficiently large length. -/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Loop (debt)
variable {x : Word} {f : Word → Word} {n : Word → ℕ}

/-- Keep an explicit reserve of more tags than any polynomial scan.
The reserve is implicit; only the addressed tags are ever built. -/
def count (x : Word) := x.length*x.length
def expand (x : Word) := board (count x) x

theorem count_fp : UnaryFn count := (UnaryFn.length id_mem_FP).mul (UnaryFn.length id_mem_FP)
theorem expand_fp : expand ∈ FP := board_fp id_mem_FP count_fp

def trial (f : Word → Word) (z : Word) :=
  let x := pairFst z
  hit f (count x) x (Nat.toBitsLE (count x) (pairSnd z).length)

theorem trial_fp (hf : f ∈ FP) : FPPred (trial f) := by
  have size := count_fp.comp pairFst_mem_FP
  have word := mem_FP_comp pairFst_mem_FP expand_fp
  have tag := toBitsLE_mem_FP size UnaryFn.index
  have probe := anchor_fp word tag
  have action := mem_FP_comp (mem_FP_pair word probe) hf
  exact hidden_fp size word action

def scan (f : Word → Word) (n : Word → ℕ) (x : Word) :=
  ∃ i < n x, hit f (count x) x (Nat.toBitsLE (count x) i)

theorem scan_fp (hf : f ∈ FP) (hn : UnaryFn n) : FPPred (scan f n) := by
  apply (FPPred.exists_lt hn (trial_fp hf)).of_iff
  intro z
  simp only [scan,trial,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem scan_sound (h : scan f n x) : x ∈ SAT.language := by
  obtain ⟨_,_,ok⟩ := h
  exact sound ok

theorem scan_complete (h : x ∈ SAT.language) (le : debt f (expand x)<n x)
    (space : n x≤2^count x) : scan f n x :=
  some_hit f h le space

theorem reserve (hn : UnaryFn n) :
    ∃ B : ℕ, ∀ x : Word, B ≤ x.length → n x≤2^count x := by
  obtain ⟨p,pol⟩ := Cobham.output_length_poly_of_mem_FP hn.mem_FP
  let d := p.natDegree
  let S := ∑ i ∈ Finset.range (d+1), p.coeff i
  refine ⟨S+d+1,fun x big => ?_⟩
  have len := pol x
  rw [List.length_replicate] at len
  have pos : 1≤x.length := by omega
  calc
    _ ≤ p.eval x.length := len
    _ ≤ S*x.length^d := by
      rw [Polynomial.eval_eq_sum_range]
      unfold S
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _ ?_)
      exact Nat.pow_le_pow_right pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ x.length*x.length^d := Nat.mul_le_mul_right _ (by omega)
    _ = x.length^(d+1) := (pow_succ' _ _).symm
    _ ≤ (2^x.length)^(d+1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ ≤ 2^count x := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

/-- No time exemption for small inputs is taken in proving membership
in P; the finite exception table is supplied as a bounded-key operation. -/
theorem collapse (hf : f ∈ FP) (hn : UnaryFn n) (N : ℕ)
    (enough : ∀ x : Word, N ≤ x.length → x ∈ SAT.language → debt f (expand x)<n x) :
    P=NP := by
  obtain ⟨B,space⟩ := reserve hn
  let L := N+B
  have short := FPPred.lt (UnaryFn.length id_mem_FP) (UnaryFn.const L)
  have key := FPPred.of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const L))
    (L:=L) (fun _ => List.length_take_le _ _) (fun v => v ∈ SAT.language)
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply ((short.and key).or (scan_fp hf hn)).of_iff
  intro x
  change (x.length<L ∧ x.take L ∈ SAT.language ∨ scan f n x) ↔ x ∈ SAT.language
  constructor
  · rintro (⟨small,h⟩|hit')
    · rwa [List.take_of_length_le small.le] at h
    · exact scan_sound hit'
  · intro sat
    by_cases tiny : x.length<L
    · exact Or.inl ⟨tiny,by rwa [List.take_of_length_le tiny.le]⟩
    · unfold L at tiny
      exact Or.inr (scan_complete sat (enough x (by omega) sat) (space x (by omega)))

theorem eval_fp (q : Polynomial ℕ) :
    UnaryFn (fun x => q.eval (expand x).length) := by
  apply (UnaryFn.length (polyRulerFn_mem_FP q expand_fp)).of_eq
  exact fun _ => polyRuler_length _ _

theorem unbounded (sep : P≠NP) (hf : f ∈ FP) (p : Polynomial ℕ) (N : ℕ) :
    ∃ x : Word, N ≤ x.length ∧ x ∈ SAT.language ∧
      p.eval (expand x).length < debt f (expand x) := by
  by_contra! no
  exact sep (collapse hf ((eval_fp p).add (UnaryFn.const 1)) N
    (fun x large sat => Nat.lt_succ_of_le (no x large sat)))

end
end VerifierLift.Anchor
