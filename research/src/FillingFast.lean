import FillingWords
import Complexitylib.Classes.NP.Verifier

/-! An ordinary polynomial-time verifier. It generates the eight
literal words, checks their native 3-CNF witness relation, and
accepts a certificate of length at most 7 times the input length
plus 10. The six delimiting bits are counted. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

variable {X R T : W → W} {J K L : W → ℕ}

theorem patch_fp (r : R∈FP) (t : T∈FP) (i : UnaryFn J) (k : UnaryFn K) (l : UnaryFn L)
    (u v : Bool) :
    FPPred (fun z => patch (J z) (K z) (Assignment.get (R z)) (Assignment.get (T z)) u v (L z)=true) := by
  have y := ((FPPred.eq l i).and (FPPred.const (u=true))).or
    ((FPPred.eq l k).and (FPPred.const (v=true)))
  have p := Fence.branch y (FPPred.getBit t l) (FPPred.getBit r l)
  refine p.of_iff fun z => ?_
  rw [patch];split <;> rfl

theorem set_fp (r : R∈FP) (t : T∈FP) (i : UnaryFn J) (k : UnaryFn K) (l : UnaryFn L)
    (u v d : Bool) :
    FPPred (fun z => put 0 d (patch (J z) (K z) (Assignment.get (R z))
      (Assignment.get (T z)) u v) (L z)=true) := by
  have q := Fence.branch (FPPred.eq l (UnaryFn.const 0)) (FPPred.const (d=true))
    (patch_fp r t i k l u v)
  refine q.of_iff fun z => ?_
  by_cases a : L z=0
  · rw [a,bit,ite_eq_left rfl]
  rw [off _ _ a,ite_eq_right a]

theorem offer_fp (x : X∈FP) (r : R∈FP) (t : T∈FP) (i : UnaryFn J) (k : UnaryFn K)
    (u v d : Bool) :
    (fun z => word (X z) (R z) (T z) (J z) (K z) u v d)∈FP := by
  have q := (set_fp (mem_FP_comp pairFst_mem_FP r) (mem_FP_comp pairFst_mem_FP t)
    i.lift k.lift UnaryFn.index u v d).flag_mem_FP
  unfold word Assignment.ofFn
  apply bitwise_mem_FP ((UnaryFn.length x).add (UnaryFn.const 1)).mem_FP q
  intro z m
  simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate]
  cases put 0 d (patch (J z) (K z) (Assignment.get (R z)) (Assignment.get (T z)) u v) m <;> rfl

theorem pair_check (x : X∈FP) (r : R∈FP) (t : T∈FP) (i : UnaryFn J) (k : UnaryFn K) :
    FPPred (fun z => checks (X z) (R z) (T z) (J z) (K z)) := by
  have y : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  let P := fun z u v d => ThreeSAT.Witness (X z) (word (X z) (R z) (T z) (J z) (K z) u v d)
  have h (u v d) : FPPred (fun z => P z u v d) :=
    (y.comp (mem_FP_pair x (offer_fp x r t i k u v d))).of_iff
      (fun _ => mem_pairLang_pair _ _ _)
  have f (u v) : FPPred (fun z => ∃ d, P z u v d) :=
    Elevator.Middle.exists_bool_fp (h u v)
  have g : FPPred (fun z => ∀ u v, ∃ d, P z u v d) := by
    refine (((f false false).and (f false true)).and ((f true false).and (f true true))).of_iff
      fun z => ?_
    simp only [Bool.forall_bool]
  exact ((h false false false).and (h false false true).not).and
    (((h true true true).and (h true true false).not).and g)

def budget (x : W) := 7*x.length+10
def app (x y : W) :=
  y.length≤budget x ∧ checks x (pairFst y) (pairFst (pairSnd y))
    (pairFst (pairSnd (pairSnd y))).length (pairSnd (pairSnd (pairSnd y))).length
def verifier : Language := {z | app (pairFst z) (pairSnd z)}
theorem fast : verifier∈P := by
  have n := ((UnaryFn.const 7).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 10)
  have v := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have w := mem_FP_comp v pairSnd_mem_FP
  apply FPPred.mem_P
  exact (FPPred.le (UnaryFn.length pairSnd_mem_FP) n).and
    (pair_check pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
      (mem_FP_comp v pairFst_mem_FP) (UnaryFn.length (mem_FP_comp w pairFst_mem_FP))
      (UnaryFn.length (mem_FP_comp w pairSnd_mem_FP)))

theorem in_np : language∈NP := by
  apply mem_NP_of_poly_witness (7*Polynomial.X+10) fast
  · intro x y h
    have l := h.1
    simpa [budget] using l
  intro x
  simp only [verifier,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨φ,rfl,h,d⟩
    obtain ⟨r,t,i,k,u,v,l,m,g⟩ := pack h d
    refine ⟨pair r (pair t (pair (List.replicate i true) (List.replicate k true))),?_⟩
    simp only [app,budget,pairFst_pair,pairSnd_pair,pair_length,List.length_replicate,g,
      and_true,u,v]
    unfold width at *;omega
  rintro ⟨y,_,h⟩;exact sound h
end
end KnotRoundTrip.Next.Filling
