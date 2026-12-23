import ScopeWidth

/-! A flag entry is a projection of the ordinary 3-SAT witness relation. The cost argument uses the same uniform machine for all questions, not a separate finite lookup table for every input length. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open BarrierRoundTrip
def matchesWord (x : W) (j : ℕ) (w : W) :=
  ThreeSAT.Witness x w ∧ satisfied (Assignment.get w) (ask (width (source x)) j)
def lookup (x : W) (j : ℕ) := ∃ w, matchesWord x j w

theorem equivalence (x : W) (t : Probe (width (source x))) :
    lookup x (index t) ↔ reaches (source x) t := by
  simp only [lookup,matchesWord,decoded]
  constructor
  · rintro ⟨w,l,r⟩
    exact ⟨_,((ticket _ _).mp l).2,r⟩
  rintro ⟨a,q,b,c,d⟩
  have k (i : Mark (width (source x))) (y : observed a i) :
      Assignment.get (save x a) i.1.val=i.2 := (stored x a (i.1.isLt.trans_le (fits _))).trans y
  exact ⟨save x a,(passes _ _).mpr q,k _ b,k _ c,k _ d⟩

variable {f : W → W} {u : W → ℕ × Bool}
theorem test_token (e : f∈FP) (v : Token u) :
    FPPred (fun z => Assignment.get (f z) (u z).1=(u z).2) := by
  have t : FPPred (fun z => Assignment.get (f z) (u z).1=true) := FPPred.getBit e v.value
  exact (cmp t v.flag).of_iff fun z => Bool.eq_iff_iff.symm

def askCheck : Language :=
  {z | matchesWord (pairFst (pairFst z)) (pairSnd (pairFst z)).length (pairSnd z)}
def askSet : Language := {z | lookup (pairFst z) (pairSnd z).length}
theorem checked (eq : P=NP) : askCheck∈P := by
  have g := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  obtain ⟨l,m,r⟩ := questions ((width_fp eq).comp g) (UnaryFn.index.comp pairFst_mem_FP)
  exact FPPred.mem_P ((verify g pairSnd_mem_FP).and
    ((test_token pairSnd_mem_FP l).and
      ((test_token pairSnd_mem_FP m).and (test_token pairSnd_mem_FP r))))
theorem lookup_P (eq : P=NP) : askSet∈P := by
  rw [eq]
  apply mem_NP_of_linear_witness (checked eq)
  intro z
  simp only [askSet,lookup,askCheck,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  exact ⟨fun ⟨w,p⟩ => ⟨w,(ThreeSAT.witness_length_le _ _ p.1).trans
      (Nat.succ_le_succ (pairFst_length_le z)),p⟩,fun ⟨w,_,v⟩ => ⟨w,v⟩⟩
theorem lookup_fp {g : W → ℕ} (eq : P=NP) (v : f∈FP) (p : UnaryFn g) :
    FPPred (fun z => lookup (f z) (g z)) := by
  have h : FPPred (fun z => z∈askSet) := exists_decisionFn_of_mem_P (lookup_P eq)
  refine (h.comp (mem_FP_pair v p.mem_FP)).of_iff fun z => ?_
  simp only [askSet,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,List.length_replicate]

end
end KnotRoundTrip.Next.Scope
