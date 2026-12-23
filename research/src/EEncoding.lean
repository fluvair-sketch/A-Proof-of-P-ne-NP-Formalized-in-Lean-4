import ULink
import VLSingleAccess
import VLUniform

/-! Make all prefixes of a fixed instance the same input length.
Every step towards a witness flips exactly one bit at a known site.
This uses the actual pairFst, including early termination. -/
namespace KnotRoundTrip.Next.Edge
open Complexity Complexity.SAT
open PNP.TriangleSimulation (Probe)
open Universal.Link (number)
open scoped Classical
noncomputable section
abbrev W := List Bool

def rest : ℕ → W
  | 0 => []
  | n+1 => false::true::rest n
def addr (x a : W) := SAT.doubleBits a ++ rest (x.length+2-a.length)
def word (x a : W) := pair x (addr x a)
def parse (w : W) := pair (pairFst w) (pairFst (pairSnd w))
def Y (c : Probe) (x a : W) := (number c (word x a):Universal.Small.F)=1

theorem readout (c : Probe) (x a : W) : Y c x a ↔ c.answer (word x a)=1 :=
  Universal.Link.value c _

theorem parse_fp : parse ∈ FP :=
  mem_FP_pair pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

theorem decode (a : W) (n : ℕ) : pairFst (SAT.doubleBits a++rest n)=a := by
  induction a with
  | nil =>
    cases n <;> rfl
  | cons b a ih =>
    cases b <;> rw [SAT.doubleBits_cons,List.cons_append,List.cons_append,pairFst,ih]

theorem recover (x a : W) : parse (word x a)=pair x a := by
  rw [parse,word,pairFst_pair,pairSnd_pair,addr,decode]

theorem remaining (n : ℕ) : (rest n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rest,List.length_cons,List.length_cons,ih];omega

theorem size {x a : W} (h : a.length≤x.length+1) : (word x a).length=4*x.length+6 := by
  rw [word,pair_length,addr,List.length_append,SAT.doubleBits_length,remaining]
  omega

theorem start_fp : (fun x => word x []) ∈ FP := by
  have bound := (UnaryFn.length id_mem_FP).add (UnaryFn.const 2)
  have store := flatMap_range_mem_FP (constFn_mem_FP [false,true]) bound.mem_FP
  have test (l : List ℕ) : (l.flatMap (fun _ => [false,true]))=rest l.length := by
    induction l with
    | nil => rfl
    | cons a t ih => rw [List.flatMap_cons,ih,List.length_cons,rest];rfl
  apply mem_FP_pair id_mem_FP
  apply mem_FP_of_eq store
  intro x
  simp only [test,List.length_range,List.length_replicate,id_eq]
  rfl

theorem start_read (c : Probe) (d : 0<c.degree) : FPPred (fun x => Y c x []) :=
  ((RollProbe.probe c d (fun i => i=1)).comp start_fp).of_iff fun _ => (readout _ _ _).symm

def adjacent (u v : W) (k : ℕ) := ∃ l t b,
  l.length=k ∧ u=l++b::t ∧ v=l++(!b)::t
def site (x a : W) (b : Bool) := 2*x.length+2+2*a.length+(if b then 0 else 1)

theorem flip {x a : W} (h : a.length≤x.length) (b : Bool) :
    adjacent (word x a) (word x (a++[b])) (site x a b) := by
  let l := delimit x ++ SAT.doubleBits a
  let n := x.length+1-a.length
  have e : word x a=l++false::true::rest n := by
    rw [word,pair,addr,show x.length+2-a.length=n+1 by unfold n;omega,rest,←List.append_assoc]
  have f : word x (a++[b])=l++b::b::rest n := by
    have cat : SAT.doubleBits (a++[b])=SAT.doubleBits a++[b,b] := by
      simp [SAT.doubleBits]
    rw [word,pair,addr,cat,List.length_append,List.length_cons,List.length_nil,
      show x.length+2-(a.length+(0+1))=n by unfold n;omega]
    simp [l,List.append_assoc]
  have len : l.length=2*x.length+2+2*a.length := by
    rw [show l=delimit x++SAT.doubleBits a from rfl,List.length_append,
      delimit_length,SAT.doubleBits_length]
  rw [e,f]
  cases b
  · exact ⟨l++[false],rest n,true,by simp [site,len],by simp,by simp⟩
  exact ⟨l,true::rest n,false,by simpa [site] using len,rfl,rfl⟩

end
end KnotRoundTrip.Next.Edge
