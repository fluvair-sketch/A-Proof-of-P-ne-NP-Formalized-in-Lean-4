import AnyPrint
import AnyCover

/-! Each local test has a uniform polynomial running time on all inputs. The ball of radius 24 is around a computable periodic bitstring. Equality with the true table on yes instances will use a separate logical argument. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request Token)
variable {p : Key} {A B : W → W} {g : W → ℕ}
theorem page_fp (p : Key) : (fun z => page z p)∈FP := included_fp (fun q => q≠p)
theorem buf_fp (p : Key) : (fun z => buf z p)∈FP :=
  Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP text_fp (page_fp p)) (constFn_mem_FP _)
theorem login (i : ℕ) (p : Key) : home i=p ↔ (i-3)/4%8=num p := by
  constructor
  · intro h;rw [←h]
    exact (legal_num ⟨(i-3)/4%8,by omega⟩).symm
  intro h
  rw [home,h,(canonical p).1]
theorem free_fp (p : Key) (u : UnaryFn g) : FPPred (fun z => freeAt p (g z)) := by
  have a := FPPred.le (UnaryFn.const 3) u
  have b := FPPred.eq (((u.sub (UnaryFn.const 3)).div (UnaryFn.const 4)).mod (UnaryFn.const 8))
    (UnaryFn.const (num p))
  exact (a.not.or b.not).of_iff fun z => by simp only [freeAt,ne_eq,login];tauto
theorem blank_fp (p : Key) : FPPred (fun z => blank p (pairSnd z).length=true) := by
  have x := UnaryFn.index.sub (UnaryFn.const 3)
  have y := FPPred.eq (x.mod (UnaryFn.const 4)) (UnaryFn.const 1)
  have l := FPPred.eq (((x.div (UnaryFn.const 4)).mod (UnaryFn.const 8)).div (UnaryFn.const 2))
    (UnaryFn.const (num p/2))
  exact (y.and l).of_iff fun z => by unfold blank; exact decide_eq_true_iff.symm

theorem seed_fp (p : Key) : (fun z => Scope.save (buf z p) (blank p))∈FP :=
  Fourth.by_digits (f:=fun _ => blank p) ((UnaryFn.length (buf_fp p)).add (UnaryFn.const 1))
    (blank_fp p)
theorem copy_fp (s : A∈FP) (t : B∈FP) :
    (fun z => Scope.save (A z) (Assignment.get (B z)))∈FP :=
  Fourth.by_digits (f:=fun z => Assignment.get (B z))
    ((UnaryFn.length s).add (UnaryFn.const 1))
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP t) UnaryFn.index)
theorem front_fp (p : Key) (t : B∈FP) :
    FPPred (fun z => key (Assignment.get (B z))=p) := by
  have q (i : ℕ) (b : Bool) : FPPred (fun z => Assignment.get (B z) i=b) :=
    Scope.test_token (u:=fun _ => (i,b)) t ⟨UnaryFn.const i,FPPred.const _⟩
  exact ((q 0 p.1).and ((q 1 p.2.1).and (q 2 p.2.2))).of_iff fun z => by
    simp only [key,Prod.ext_iff]
theorem partial_fp (p : Key) (s : A∈FP) (t : B∈FP) :
    FPPred (fun z => partialOK (A z) p (Assignment.get (B z))) := by
  have u := mem_FP_comp s (page_fp p)
  exact ((front_fp p t).and (Scope.verify u (copy_fp u t))).of_iff fun z => by
    simp only [Function.comp_apply,partial_iff,Scope.passes]

variable {q : W → Request}
theorem test_fp (s : A∈FP) (v : Fourth.Easy q) :
    FPPred (fun z => test (A z) (q z)) := by
  have l (p : Key) : FPPred (fun z => avoids p (q z)) := by
    have m := (free_fp p v.1.value).and
      ((free_fp p v.2.1.value).and (free_fp p v.2.2.value))
    exact m.of_iff fun z => by simp [avoids,pins]
  have p (d : Key) (f g : W → W) (u : f∈FP) (t : g∈FP) :
      FPPred (fun z => localRun (A (f z)) (q (f z)) d (g z)) :=
    (partial_fp d (mem_FP_comp u s) t).and
      ((Scope.test_token t (Fourth.plug v.1 u)).and
        ((Scope.test_token t (Fourth.plug v.2.1 u)).and (Scope.test_token t (Fourth.plug v.2.2 u))))
  have f (d : Key) := (l d).and (Fourth.nearby_fp (Q:=fun z => localRun (A z) (q z) d)
    (mem_FP_comp s (seed_fp d)) (p d) 24)
  have c (i j : Bool) := (f (i,j,false)).or (f (i,j,true))
  have b (i : Bool) := (c i false).or (c i true)
  exact ((b false).or (b true)).of_iff fun z => by
    simp only [test,Key,Prod.exists,Bool.exists_bool,Function.comp_apply]

end
end KnotRoundTrip.Next.AnyTicket
