import VLUniform

/-!
No tags are needed to realize every SAT tensor at the original bit
length. Detect positive literals at the beginning of a clause by
looking only at aligned pairs: 10 is the clause boundary, 11 the
positive sign, 11...11 the unary variable, and 01 ends the literal.
-/
namespace VerifierLift.First
noncomputable section
open Complexity Complexity.SAT
open scoped Classical
open Source (Word)

def starts (x : Word) (i : ℕ) :=
  x.take 4 = [true,false,true,true] ∧ ((x.drop 4).takeWhile id).length = 2*i

def scans (x : Word) (i : ℕ) := ∃ k, starts (x.drop (2*k)) i
def after (x : Word) (i : ℕ) :=
  x.take 2 = [true,true] ∧ ((x.drop 2).takeWhile id).length = 2*i
def sent (x : Word) := true :: false :: x
def seen (x : Word) (i : ℕ) :=
  ∃ k < (sent x).length, starts ((sent x).drop (2*k)) i
def assignment (x : Word) :=
  (List.range (x.length+1)).map (fun i => decide (seen x i))

theorem pair_step (a b : Bool) (x : Word) (i : ℕ) :
    scans (a :: b :: x) i ↔ (a = true ∧ b = false ∧ after x i) ∨ scans x i := by
  have zero : starts (a::b::x) i ↔ a=true ∧ b=false ∧ after x i := by
    cases a <;> cases b <;> simp [starts,after,List.take_succ_cons,List.drop_succ_cons]
  have step (k : ℕ) : (a::b::x).drop (2*(k+1)) = x.drop (2*k) := by
    rw [Nat.mul_succ,List.drop_succ_cons,List.drop_succ_cons]
  constructor
  · rintro ⟨_|k,h⟩
    · exact Or.inl (zero.mp h)
    · exact Or.inr ⟨k,(step k) ▸ h⟩
  · rintro (h|⟨k,h⟩)
    · exact ⟨0,zero.mpr h⟩
    · exact ⟨k+1,by rw [step];exact h⟩

theorem skip_data (w x : Word) (i : ℕ) :
    scans (doubleBits w ++ x) i ↔ scans x i := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append,pair_step,ih]
    cases b <;> simp

theorem skip_clause (c : Clause) (x : Word) (i : ℕ) :
    scans (c.encode ++ x) i ↔ scans x i := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [Clause.encode_cons,List.append_assoc,List.append_assoc,skip_data]
    simpa [pair_step] using ih

theorem lead (l : Lit) (c : Clause) (x : Word) (i : ℕ) :
    after (Clause.encode (l::c) ++ x) i ↔ l = ⟨true,i⟩ := by
  have run (n : ℕ) (u : Word) :
      ((List.replicate n true ++ false::u).takeWhile id).length = n := by
    rw [List.takeWhile_append_of_pos (by intro a h;simpa using (List.eq_of_mem_replicate h))]
    simp
  rcases l with ⟨b,v⟩
  cases b <;> simp [after,Clause.encode_cons',List.append_assoc,run]

theorem empty (x : Word) (i : ℕ) (e : x = []) : ¬ scans x i := by
  subst x
  simp [scans,starts]

theorem scan_formula (φ : CNF) (i : ℕ) :
    scans (sent φ.encode) i ↔ ∃ t, (⟨true,i⟩::t : Clause) ∈ φ := by
  induction φ with
  | nil => simp [scans,starts,sent,List.drop, List.take] <;>
      intro k <;> cases k <;> simp [Nat.mul_succ,List.drop_succ_cons]
  | cons c φ ih =>
    rw [sent,pair_step,CNF.encode_cons,List.append_assoc,skip_clause]
    change (true = true ∧ false = false ∧ after (c.encode ++ sent (CNF.encode φ)) i) ∨
      scans (sent (CNF.encode φ)) i ↔ _
    rw [ih]
    cases c with
    | nil => simp [after,sent]
    | cons l t =>
      rw [lead]
      simp only [true_and,List.mem_cons,List.cons.injEq,exists_or]
      simp [eq_comm]

theorem finite_scan (x : Word) (i : ℕ) : seen x i ↔ scans (sent x) i := by
  constructor
  · exact fun ⟨k,_,h⟩ => ⟨k,h⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_,h⟩
    by_contra! large
    have eq : (sent x).drop (2*k) = [] := List.drop_eq_nil_of_le (by omega)
    simp [eq,starts] at h

theorem query (φ : CNF) (i : ℕ) (inside : i ≤ φ.encode.length) :
    Assignment.get (assignment φ.encode) i = true ↔ ∃ t, (⟨true,i⟩::t : Clause) ∈ φ := by
  have short : i < (assignment φ.encode).length := by simp [assignment];omega
  rw [Assignment.get,List.getElem?_eq_getElem short,Option.getD_some]
  simp only [assignment,List.getElem_map,List.getElem_range,decide_eq_true_eq,
    finite_scan,scan_formula]

theorem sent_fp {x : Word → Word} (h : x ∈ FP) : (fun z => sent (x z)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true,false]) h

theorem starts_fp {x : Word → Word} {p : Word → ℕ} (h : x ∈ FP) (hp : UnaryFn p) :
    FPPred (fun z => starts (x z) (p z)) :=
  (BarrierRoundTrip.Board.eq_fp (take_mem_FP h (UnaryFn.const 4)) (constFn_mem_FP _)).and
    (FPPred.eq (UnaryFn.leadingTrueLength (drop_mem_FP h (UnaryFn.const 4))) ((UnaryFn.const 2).mul hp))

theorem seen_fp : FPPred (fun z => seen (pairFst z) (pairSnd z).length) := by
  have len := UnaryFn.length (sent_fp pairFst_mem_FP)
  have src := sent_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have check := starts_fp (drop_mem_FP src ((UnaryFn.const 2).mul UnaryFn.index)) UnaryFn.index.lift
  apply (FPPred.exists_lt len check).of_iff
  intro z
  simp only [seen,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem fast : assignment ∈ FP := by
  apply bitwise_mem_FP ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)).mem_FP
    seen_fp.flag_mem_FP
  intro x i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]

end
end VerifierLift.First
