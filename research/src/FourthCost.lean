import FourthCover

/-! A single polynomial running-time bound for all ternary coordinates, proved by a fixed number of bounded quantifiers. The global exponent is not being interpreted as a practical time estimate. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Token Request)
variable {A B : W → W} {q : W → Request} {c d : Bool}

theorem blank_fp (c d : Bool) : FPPred (fun z => blank c d (pairSnd z).length=true) := by
  have r := (UnaryFn.index.sub (UnaryFn.const 6)).mod (UnaryFn.const 5)
  have k := FPPred.eq r (UnaryFn.const 1)
  have l := FPPred.eq r (UnaryFn.const 2)
  refine ((k.and (FPPred.const (c=true))).or
    (k.not.and (l.and (FPPred.const (d=true))))).of_iff fun z => ?_
  unfold blank
  split_ifs <;> simp_all
theorem seed_fp (c d : Bool) : (fun z => Scope.save (text z) (blank c d))∈FP :=
  by_digits (f:=fun _ => blank c d) ((UnaryFn.length text_fp).add (UnaryFn.const 1)) (blank_fp c d)
theorem plug {f : W → ℕ × Bool} (h : Token f) (p : A∈FP) : Token (fun z => f (A z)) :=
  ⟨h.value.comp p,h.flag.comp p⟩

def Easy (q : W → Request) :=
  Token (fun z => (q z).1) ∧ Token (fun z => (q z).2.1) ∧ Token (fun z => (q z).2.2)
theorem test_fp (s : A∈FP) (v : Easy q) : FPPred (fun z => test (A z) (q z)) := by
  have pred (f g : W → W) (p : f∈FP) (t : g∈FP) :
      FPPred (fun z => real (A (f z)) (q (f z)) (g z)) := by
    have x := mem_FP_comp (mem_FP_comp p s) text_fp
    exact (Scope.verify x t).and
      ((Scope.test_token t (plug v.1 p)).and
        ((Scope.test_token t (plug v.2.1 p)).and (Scope.test_token t (plug v.2.2 p))))
  have k (c d) : FPPred (fun z =>
      nearby (real (A z) (q z)) 30 (Scope.save (text (A z)) (blank c d))) :=
    nearby_fp (Q:=fun z => real (A z) (q z)) (mem_FP_comp s (seed_fp c d)) pred 30
  exact (((k false false).or (k false true)).or ((k true false).or (k true true))).of_iff
    (fun z => by simp only [test,Bool.exists_bool])

def testRow (z : W) (i : ℕ) := test z (Scope.ask (Scope.Arity.arity (text z)) i)
def one (z : W) (i : ℕ) (b : Bool) :=
  (text z).length+1 ≤ i ∨ test z ((i,b),(i,b),(i,b))
theorem row_fp {g : W → ℕ} (a : A∈FP) (p : UnaryFn g) :
    FPPred (fun z => testRow (A z) (g z)) := by
  have k := mem_FP_comp a text_fp
  exact test_fp a (q:=fun z => Scope.ask (Scope.Arity.arity (text (A z))) (g z))
    (Scope.questions (Scope.Arity.arity_fp.comp k) p)
theorem one_fp {g : W → ℕ} (a : A∈FP) (p : UnaryFn g) (d : Bool) :
    FPPred (fun z => one (A z) (g z) d) := by
  have q : Token (fun z => (g z,d)) := ⟨p,FPPred.const (d=true)⟩
  have m := test_fp a (q:=fun z => ((g z,d),(g z,d),(g z,d))) ⟨q,q,q⟩
  exact (FPPred.le ((UnaryFn.length (mem_FP_comp a text_fp)).add (UnaryFn.const 1)) p).or m

end
end KnotRoundTrip.Next.Fourth
