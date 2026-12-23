import JTrace
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Pi.Basic

/-! The full five-qubit infinitesimal calculation, with no complex
numbers. Each swap exchanges one of the four base sites with the
reader. The 32 diagonal entries of the square are summed in ℤ. -/
namespace KnotRoundTrip.Next.Jones.Five
abbrev Basis := Bool × Bool × Bool × Bool × Bool
abbrev V := Basis → ℤ
abbrev Op := AddMonoid.End V

def wire (p : Basis → Basis) : Op where
  toFun v := v ∘ p
  map_zero' := rfl
  map_add' _ _ := rfl

def p0 : Op := wire fun ⟨a,b,c,d,e⟩ => (e,b,c,d,a)
def p1 : Op := wire fun ⟨a,b,c,d,e⟩ => (a,e,c,d,b)
def p2 : Op := wire fun ⟨a,b,c,d,e⟩ => (a,b,e,d,c)
def p3 : Op := wire fun ⟨a,b,c,d,e⟩ => (a,b,c,e,d)
def bracket := lie p0 (lie p1 (lie p2 p3))
def both (v : Bool → ℤ) := v false+v true
def diagonal (x : Op) (i : Basis) : ℤ := x (fun j => if j=i then 1 else 0) i
def tr (x : Op) := both fun a => both fun b => both fun c => both fun d =>
  both fun e => diagonal x (a,b,c,d,e)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem raw : tr (bracket*bracket)= -192 := by decide +kernel

def base (p : Op) := 2*p-1
def start := lie (base p0) (lie (base p1) (lie (base p2) (base p3)))

theorem scalar {B : Type} [Ring B] (x y z w : B) :
    lie (2*x-1) (lie (2*y-1) (lie (2*z-1) (2*w-1)))=16*lie x (lie y (lie z w)) := by
  unfold lie
  noncomm_ring

theorem square {B : Type} [Ring B] (x : B) : (16*x)*(16*x)=(256:ℕ) • (x*x) := by
  rw [nsmul_eq_mul]
  norm_num;noncomm_ring

theorem scale (n : ℕ) (v : Op) : tr (n • v)=(n:ℤ)*tr v := by
  have point (i : Basis) : diagonal (n • v) i=(n:ℤ)*diagonal v i := by
    unfold diagonal
    change (n • v) _ i=_
    simp
  simp only [tr,both,point,mul_add]

theorem actual : tr (start*start)= -49152 := by
  have e : start=16*bracket := scalar _ _ _ _
  rw [e,square,scale,raw];decide

/-- The formal Jones leading residue before the bracket d and the
change of variable t=A²−1=e^(-h/2)−1. At A=1 the unnormalised
closing trace is the NEGATIVE ordinary trace on five strands. -/
theorem coefficient8 {R A : Type} [CommRing R] [Ring A] [Algebra R A]
    (q : Trace R A) (p : Point R A Op)
    (spec : R → ℤ) (consistent : ∀ a, spec (q.f a)= -tr (p.at0 a))
    (x y z w : Aˣ) (root : quadratic R x)
    (a : lead p 1 x (base p0)) (b : lead p 1 y (base p1))
    (c : lead p 1 z (base p2)) (d : lead p 1 w (base p3)) :
    ∃ t : R, 2*(q.f (word x (word y (word z w)) : A)-q.f 1)=p.t^8*t ∧
      spec t=49152 ∧ spec t= -48*(2*(-2)*2^8) := by
  have inner := step c d (by decide) (by decide)
  have middle := step b inner (by decide) (by decide)
  obtain ⟨t,h,k⟩ := coefficient q a middle (by decide) (by decide) root
  change p.at0 t=start*start at k
  refine ⟨q.f t,h,?_⟩
  rw [consistent,k,actual]
  decide

end KnotRoundTrip.Next.Jones.Five
