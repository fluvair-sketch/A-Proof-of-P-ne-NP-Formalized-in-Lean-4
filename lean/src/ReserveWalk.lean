import FeasibleReserve
import EPad

/-! A uniform indexed family of Boolean observers. A single index is
kept for the entire self-reduction. The observer's arguments are just
the newly printed public board and its index. The external proof uses
the original formula to generate queries and verify the last word.
No equality hypothesis is used to construct or time the trials. -/
namespace KnotRoundTrip.Next.Feasible.Reserve
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def state (x i p : W) := pair (pair i x) p
def origin (t : W) := pairSnd (pairFst t)
def index (t : W) := pairFst (pairFst t)
def select (D : Language) (x i p : W) := decide (pair (node x p) i∈D)
def step (D : Language) (t : W) :=
  if ThreeSAT.Witness (origin t) (pairSnd t) then t else
    t ++ [select D (origin t) (index t) (pairSnd t)]
def trial (D : Language) (x i : W) :=
  pairSnd ((step D)^[x.length+1] (state x i []))
def success (D : Language) (x i : W) := ThreeSAT.Witness x (trial D x i)

theorem witness_test {x y : W → W} (p : x∈FP) (q : y∈FP) :
    FPPred (fun t => ThreeSAT.Witness (x t) (y t)) := by
  have a : FPPred (fun u => u∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (a.comp (mem_FP_pair p q)).of_iff fun _ => mem_pairLang_pair _ _ _

variable {D : Language} {x i p : W}

theorem step_fp (d : D∈P) : step D∈FP := by
  have x : origin∈FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have a : index∈FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have f : FPPred (fun t => t∈D) := exists_decisionFn_of_mem_P d
  have e := f.comp (mem_FP_pair (node_fp x pairSnd_mem_FP) a)
  exact (witness_test x pairSnd_mem_FP).ite_mem_FP id_mem_FP
    (Cobham.appendFn_mem_FP id_mem_FP e.flag_mem_FP)

theorem step_size (D : Language) (t : W) : (step D t).length≤t.length+1 := by
  rw [step];split <;> simp

theorem success_fp (d : D∈P) :
    FPPred (fun t => success D (pairFst t) (pairSnd t)) := by
  have begin := mem_FP_pair (mem_FP_pair pairSnd_mem_FP pairFst_mem_FP) (constFn_mem_FP [])
  have bound := ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP
  have run := iterate_mem_FP_of_step_le (step_fp d) begin bound 1 (fun t n _ => by
    rw [Function.iterate_succ_apply'];exact step_size _ _)
  have r : (fun t => trial D (pairFst t) (pairSnd t))∈FP := by
    refine mem_FP_of_eq (mem_FP_comp run pairSnd_mem_FP) fun t => ?_
    simp only [trial,state,Function.comp_apply,List.length_replicate]
  exact witness_test pairFst_mem_FP r

theorem update (D : Language) (x i p : W) :
    step D (state x i p)=if ThreeSAT.Witness x p then state x i p
      else state x i (p++[select D x i p]) := by
  simp only [step,state,origin,index,pairFst_pair,pairSnd_pair]
  split
  · rfl
  exact List.append_assoc (delimit _) _ _

def lost (D : Language) (x i p : W) :=
  Live x p ∧ ¬ThreeSAT.Witness x p ∧ ¬Live x (p++[select D x i p])
def occurs (D : Language) (x i : W) (p : W) :=
  ∃ j<x.length+1, (step D)^[j] (state x i [])=state x i p ∧
    p.length=j ∧ lost D x i p

theorem walk (D : Language) (i : W) (v : Live x p) (n : ℕ)
    (l : x.length+1≤p.length+n) :
    ThreeSAT.Witness x (pairSnd ((step D)^[n] (state x i p))) ∨
    ∃ j<n, ∃ r, (step D)^[j] (state x i p)=state x i r ∧
      r.length=p.length+j ∧ lost D x i r := by
  induction n generalizing p with
  | zero =>
    obtain ⟨w,t,u,rfl⟩ := v
    have len := ThreeSAT.witness_length_le _ _ t
    rw [List.length_append] at len
    have e : u=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e,List.append_nil] at t
    left;simpa only [Function.iterate_zero_apply,state,pairSnd_pair] using t
  | succ n ih =>
    by_cases t : ThreeSAT.Witness x p
    · have u : step D (state x i p)=state x i p := by rw [update,ite_eq_left t]
      left
      rw [Function.iterate_fixed u,state,pairSnd_pair];exact t
    have f : step D (state x i p)=state x i (p++[select D x i p]) := by
      rw [update,ite_eq_right t]
    by_cases a : Live x (p++[select D x i p])
    · rcases ih a (by rw [List.length_append,List.length_singleton];omega) with
        h|⟨j,b,r,q,m,h⟩
      · left;rw [Function.iterate_succ_apply,f];exact h
      right;refine ⟨j+1,Nat.succ_lt_succ b,r,?_,?_,h⟩
      · rw [Function.iterate_succ_apply,f,q]
      rw [m,List.length_append,List.length_singleton];omega
    exact .inr ⟨0,Nat.succ_pos _,p,rfl,rfl,v,t,a⟩

theorem failure (D : Language) (i : W) (h : x∈ThreeSAT.language)
    (no : ¬success D x i) : ∃ p, occurs D x i p := by
  obtain ⟨w,t⟩ := (ThreeSAT.mem_language_iff_witness _).mp h
  have v : Live x [] := ⟨w,t,List.nil_prefix⟩
  obtain ⟨j,l,r,f,n,b⟩ := (walk D i v (x.length+1) (by simp)).resolve_left no
  exact ⟨r,j,l,f,by simpa using n,b⟩

end
end KnotRoundTrip.Next.Feasible.Reserve
