import ArityRecovery

/-! Check a three-position question against a real original witness at the physical arity. All query addresses share one existential language. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

def agreesAt (x : W) (j : ℕ) (w : W) :=
  ThreeSAT.Witness x w ∧ satisfied (Assignment.get w) (ask (arity x) j)
def extension (x : W) (j : ℕ) := ∃ w, agreesAt x j w
theorem semantics (t : Probe (arity x)) : extension x (index t) ↔ reaches (source x) t := by
  simp only [extension,agreesAt,decoded]
  constructor
  · rintro ⟨w,l,r⟩
    exact ⟨_,((ticket _ _).mp l).2,r⟩
  rintro ⟨p,q,b,c,d⟩
  have k (i : Mark (arity x)) (y : observed p i) :
      Assignment.get (save x p) i.1.val=i.2 := (stored x p i.1.isLt).trans y
  exact ⟨save x p,(passes _ _).mpr q,k _ b,k _ c,k _ d⟩

def rowCheck : Language :=
  {z | agreesAt (pairFst (pairFst z)) (pairSnd (pairFst z)).length (pairSnd z)}
def rowLanguage : Language := {z | extension (pairFst z) (pairSnd z).length}
theorem arity_fp : UnaryFn arity := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
theorem checks_P : rowCheck∈P := by
  have g := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  obtain ⟨l,m,r⟩ := questions (arity_fp.comp g) (UnaryFn.index.comp pairFst_mem_FP)
  exact FPPred.mem_P ((verify g pairSnd_mem_FP).and
    ((test_token pairSnd_mem_FP l).and
      ((test_token pairSnd_mem_FP m).and (test_token pairSnd_mem_FP r))))
theorem row_NP : rowLanguage∈NP := by
  apply mem_NP_of_linear_witness checks_P
  intro z
  simp only [rowLanguage,extension,rowCheck,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  exact ⟨fun ⟨w,p⟩ => ⟨w,(ThreeSAT.witness_length_le _ _ p.1).trans
      (Nat.succ_le_succ (pairFst_length_le z)),p⟩,fun ⟨w,_,v⟩ => ⟨w,v⟩⟩

end
end KnotRoundTrip.Next.Scope.Arity
