import OracleClasses
import OracleWindow

/-! Take one fixed index for a whole polynomial verifier, before
choosing the input. Its number is a mathematical constant, not a
requirement for a uniform compiler that discovers clock exponents. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Job)

structure Spec where
  verifier : Job
  pre : ↥FP
  lo : Polynomial ℕ
  hi : Polynomial ℕ

def serial (D : Spec) := Nat.pair D.verifier.number
  (Nat.pair (indices.choose D.pre)
    (Nat.pair (HierarchyList.number D.lo) (HierarchyList.number D.hi)))

theorem serial_inj : Function.Injective serial := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ v
  simp only [serial,Nat.pair_eq_pair] at v
  obtain ⟨e1,e2,e3,e4⟩ := v
  rw [Job.number_injective e1,indices.choose_spec e2,
    HierarchyList.injective e3,HierarchyList.injective e4]

def accepts (A : BooleanOracle) (D : Spec) (x : W) :=
  ∃ v : W, D.lo.eval x.length ≤ v.length ∧ v.length ≤ D.hi.eval x.length ∧
    test D.verifier A (D.pre.val (pair x v))=true

theorem compiles {A : BooleanOracle} {L : Language} (h : L∈nondet A) :
    ∃ D : Spec, ∀ x : W, accepts A D x ↔ x∈L := by
  obtain ⟨V,v,g,c,a,b,f⟩ := h
  obtain ⟨j,t⟩ := from_det A v
  refine ⟨⟨j,⟨g,c⟩,a,b⟩,fun x => ?_⟩
  rw [f]
  simp only [accepts,t]

def cap (D : Spec) : Polynomial ℕ :=
  (Cobham.output_length_poly_of_mem_FP D.pre.property).choose

def size (D : Spec) (x : W) :=
  time D.verifier ((cap D).eval (2*x.length+2+D.hi.eval x.length))

theorem mono (r : Polynomial ℕ) {m n : ℕ} (h : m≤n) : r.eval m≤r.eval n := by
  induction r using Polynomial.induction_on' with
  | add x y a b => rw [Polynomial.eval_add,Polynomial.eval_add];exact Nat.add_le_add a b
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

theorem ceiling {D : Spec} {x v : W} (h : v.length≤D.hi.eval x.length) :
    time D.verifier (D.pre.val (pair x v)).length≤size D x := by
  have u := (Cobham.output_length_poly_of_mem_FP D.pre.property).choose_spec (pair x v)
  have a : (pair x v).length≤2*x.length+2+D.hi.eval x.length := by rw [pair_length];omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (u.trans (mono (cap D) a)) _) _)

def request (D : Spec) (x : W) :=
  true::pair (List.replicate (serial D) false) (pair x (List.replicate (size D x) false))

theorem request_inj {D E : Spec} {x y : W} (k : request D x=request E y) :
    D=E ∧ x=y := by
  obtain ⟨r,u⟩ := pair_inj (List.cons.inj k).2
  have t := congrArg List.length r
  rw [List.length_replicate,List.length_replicate] at t
  exact ⟨serial_inj t,(pair_inj u).1⟩

theorem length (D : Spec) (x : W) : size D x < (request D x).length := by
  simp only [request,List.length_cons,pair_length,List.length_replicate];omega

theorem size_fp (D : Spec) : UnaryFn (size D) := by
  have a : UnaryFn (fun x : W => D.hi.eval x.length) :=
    (UnaryFn.length (polyRulerFn_mem_FP D.hi id_mem_FP)).of_eq
      (fun _ => polyRuler_length _ _)
  have f : (fun x : W => pair x (List.replicate (D.hi.eval x.length) false))∈FP :=
    mem_FP_pair id_mem_FP (a.replicate_mem_FP false)
  have q : UnaryFn (fun x : W => (cap D).eval (2*x.length+2+D.hi.eval x.length)) :=
    (UnaryFn.length (polyRulerFn_mem_FP (cap D) f)).of_eq
      (fun x => by rw [polyRuler_length,pair_length,List.length_replicate])
  exact (UnaryFn.const D.verifier.coeff).mul
    ((q.add (UnaryFn.const 1)).pow_const D.verifier.exponent)

theorem request_fp (D : Spec) : request D∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (mem_FP_pair (constFn_mem_FP _)
      (mem_FP_pair id_mem_FP ((size_fp D).replicate_mem_FP false)))

theorem local_truth {A B : BooleanOracle} {D : Spec} {x : W}
    (h : ∀ w : W, w.length < (request D x).length → A w=B w) :
    accepts A D x ↔ accepts B D x := by
  apply exists_congr
  intro v
  refine and_congr_right fun _ => and_congr_right fun u => ?_
  rw [local_test (A:=A) (B:=B) (j:=D.verifier) (z:=D.pre.val (pair x v))
    (fun w r => h w ((r.trans_le (ceiling u)).trans (length _ _)))]

end
end KnotRoundTrip.Next.OracleControl
