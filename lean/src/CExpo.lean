import CPrice

/-! A single formula may be preprocessed and each queried address may
be preprocessed, by arbitrary fixed FP functions, separately. The
caller's decision may use all of x. A uniform menu still incurs a
stretched-exponential price at unbounded lengths. -/
namespace KnotRoundTrip.Next.Wide
open Complexity BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open Thread (best Built ports)
open Stars (W)
open DefectTensor (Axis)
open Compare (Eligible)
open Grid (volume)
open Plain (price sound)
open scoped Classical
noncomputable section
variable {n : ℕ} {J : Type} [Fintype J]

def X (i : Axis n) := VerifierLift.Public.source true i
def Y (i : Axis n) := Positive.Lap.highest (X i)
def L (n : ℕ) := VerifierLift.Public.size n
def lengthY (n : ℕ) := 2*L n+6

theorem sat (i : Axis n) : X i∈Shores.SAT3 :=
  (VerifierLift.Public.sat true i).mpr rfl

theorem max (i : Axis n) : best (X i) (Y i) := Positive.Lap.maximum _

theorem width (i : Axis n) : (Y i).length=lengthY n := by
  rw [(max i).1.1,Shores.span,X,VerifierLift.Public.length];rfl

theorem decode (i : Axis n) : VerifierLift.Public.decode n (Shores.payload (Y i))=i := by
  have ok := (Thread.answer (max i)).2.mpr (sat i)
  exact ((VerifierLift.Public.witness true i _).mp ok).2.2.2

theorem inj : Function.Injective (@Y n) := by
  intro i j h
  exact (decode i).symm.trans ((congrArg (fun a => VerifierLift.Public.decode n (Shores.payload a)) h).trans
    (decode j))

theorem fit (i j : Axis n) : Y j∈ports (X i) := by
  rw [Thread.allowed,width,Shores.span,X,VerifierLift.Public.length];rfl

theorem cap (p : J → Probe) (h : ∀ j, Eligible (p j)) (F G : W → W)
    {M N b : ℕ} (lx : ∀ i : Axis n, (F (X i)).length ≤ M)
    (ly : ∀ i : Axis n, (G (Y i)).length ≤ N)
    (room : (M+1)*(N+1)*volume p*b < 2^n) :
    ∃ i : Axis n, ∀ y, Built (X i) y →
      ∀ d, sound (X i) y d → Cost.respects p F G (X i) d → 1+2*b ≤ price (X i) y d := by
  exact Cost.family p h F G X Y max fit inj _ _ b lx ly
    (by rwa [VerifierLift.Cross.card])

def index (z : W) := 2*VerifierLift.Anchor.count z

theorem index_fp : UnaryFn index := (UnaryFn.const 2).mul VerifierLift.Anchor.count_fp

theorem size_fp : UnaryFn (fun z => L (index z)) :=
  ((((UnaryFn.const 42).mul index_fp).mul index_fp).add
    ((UnaryFn.const 70).mul index_fp)).add (UnaryFn.const 42)

theorem eval {s : W → ℕ} (h : UnaryFn s) (p : Polynomial ℕ) :
    UnaryFn (fun z => p.eval (s z)) := by
  apply (UnaryFn.length (polyRulerFn_mem_FP p h.mem_FP)).of_eq
  exact fun z => by rw [polyRuler_length,List.length_replicate]

theorem eventual (p : J → Probe) (h : ∀ j, Eligible (p j)) {F G : W → W}
    (fp : F∈FP) (gp : G∈FP) :
    ∃ B, ∀ r≥B, ∃ x : W, x∈Shores.SAT3 ∧ x.length=L (2*(r*r)) ∧
      ∀ y, Built x y → ∀ d, sound x y d → Cost.respects p F G x d →
        1+2*2^(r*r) ≤ price x y d := by
  obtain ⟨u,hu⟩ := Cobham.output_length_poly_of_mem_FP fp
  obtain ⟨v,hv⟩ := Cobham.output_length_poly_of_mem_FP gp
  have ey : UnaryFn (fun z => lengthY (index z)) :=
    ((UnaryFn.const 2).mul size_fp).add (UnaryFn.const 6)
  have big := ((((eval size_fp u).add (UnaryFn.const 1)).mul
    ((eval ey v).add (UnaryFn.const 1))).mul (UnaryFn.const (volume p))).add (UnaryFn.const 1)
  obtain ⟨B,enough⟩ := VerifierLift.Anchor.reserve big
  refine ⟨B,fun r hr => ?_⟩
  let n := 2*(r*r)
  let M := u.eval (L n)
  let N := v.eval (lengthY n)
  have room : (M+1)*(N+1)*volume p < 2^(r*r) := by
    have e := enough (List.replicate r false) (by rwa [List.length_replicate])
    simp only [index,VerifierLift.Anchor.count,List.length_replicate] at e
    exact e
  have many : (M+1)*(N+1)*volume p*2^(r*r) < 2^n := by
    rw [show n=r*r+r*r from two_mul _,pow_add]
    exact Nat.mul_lt_mul_of_pos_right room (by positivity)
  obtain ⟨i,low⟩ := cap p h F G (n:=n) (M:=M) (N:=N) (b:=2^(r*r))
    (fun i => (hu _).trans_eq (by rw [X,VerifierLift.Public.length];rfl))
    (fun i => (hv _).trans_eq (by rw [width])) many
  exact ⟨X i,sat i,VerifierLift.Public.length _ i,low⟩

/-- The formal unbounded threshold with a single fixed menu, arbitrary
per-input decisions, and the two actual FP preprocessors. -/
theorem unbounded (p : J → Probe) (h : ∀ j, Eligible (p j)) {F G : W → W}
    (fp : F∈FP) (gp : G∈FP) (b : ℕ) :
    ∃ x∈Shores.SAT3, b ≤ x.length ∧ ∀ y, Built x y → ∀ d,
      sound x y d → Cost.respects p F G x d → 1+2*b ≤ price x y d := by
  obtain ⟨B,g⟩ := eventual p h fp gp
  let r := B+b+1
  obtain ⟨x,s,l,all⟩ := g r (by unfold r;omega)
  have a : b≤r*r := (show b≤r by unfold r;omega).trans
    (Nat.le_mul_of_pos_right r (by unfold r;omega))
  refine ⟨x,s,?_,fun y built d ok use' => ?_⟩
  · rw [l,L,VerifierLift.Public.size];omega
  · have c := all y built d ok use'
    have t := Nat.lt_two_pow_self (n:=r*r)
    omega

end
end KnotRoundTrip.Next.Wide
