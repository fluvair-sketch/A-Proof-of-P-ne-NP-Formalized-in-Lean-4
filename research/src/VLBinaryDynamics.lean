import VLInventoryValid
import PairedCone

/-!
The affine branch of the complete two-state inventory. Its only
data-dependent interior parity is the symmetric adjacent sum over F₂.
Doubling the time squares the shift. This is used below to evaluate
the two clocks without expanding the full quadratic triangle.
-/
namespace VerifierLift.Binary
open BinaryLaws Cone PNP.TriangleSimulation

abbrev Bit := Fin 2
def next (x : Line) : Line := fun i => x (i-1) + x (i+1)
def flow (x : Line) : ℕ → Line
  | 0 => x
  | n+1 => next (flow x n)

def val (r : ℕ) (x : Line) := flow x r 0

theorem double (b : Bit) : b+b=0 := by fin_cases b <;> rfl

theorem affine (x y : Line) (n : ℕ) (i : ℤ) :
    flow (x+y) n i=flow x n i + flow y n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [flow,next,ih]
    ac_rfl

theorem times (x : Line) (b : Bit) (n : ℕ) (i : ℤ) :
    flow (fun j => b*x j) n i=b*flow x n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [flow,next,ih,mul_add]

theorem shift (x : Line) (n : ℕ) : flow x (n+1)=flow (next x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg next ih

theorem square (x : Line) (n : ℕ) (i : ℤ) :
    flow x (2*n) (2*i)=flow (fun j => x (2*j)) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change Binary.next (Binary.next (flow x (2*n))) (2*i)=
      Binary.next (flow (fun j => x (2*j)) n) i
    simp only [next,show 2*i-1-1=2*(i-1) by omega,show 2*i-1+1=2*i by omega,
      show 2*i+1-1=2*i by omega,show 2*i+1+1=2*(i+1) by omega,ih]
    have pair (a b c : Bit) : a+b+(b+c)=a+c := by
      rw [← add_assoc,add_assoc a b b,double,add_zero]
    exact pair _ _ _

/-- A short recursion of explicit depth, used with a proven range. -/
def fast : ℕ → ℕ → Line → Bit
  | 0, _, x => x 0
  | l+1, n, x =>
    if n=0 then x 0
    else if n%2=0 then fast l (n/2) (fun j => x (2*j))
    else fast l (n/2) (fun j => next x (2*j))

theorem fast_correct (l n : ℕ) (x : Line) (small : n<2^l) : fast l n x=val n x := by
  induction l generalizing x n with
  | zero =>
    rw [show n=0 by rw [pow_zero] at small;omega]
    rfl
  | succ l ih =>
    rw [pow_succ] at small
    have le : n/2<2^l := by omega
    rw [fast]
    split
    · next h => subst n;rfl
    split
    · next h =>
      rw [ih _ _ le]
      exact (by simpa [val,show 2*(n/2)=n by omega] using (square x (n/2) 0).symm)
    · next h =>
      rw [ih _ _ le]
      have t : val n x=flow (next x) (2*(n/2)) (2*0) := by
        unfold val
        rw [← shift,show 2*(n/2)+1=n by omega]
        simp
      rw [t,square];rfl

theorem two (op : Bin) (x : Line) (t : ℕ) (i : ℤ) :
    run op x (t+2) i = g op (run op x t i) (run op x t (i+1)) (run op x t (i+2)) := by
  simp only [run,Cone.next,g,Int.add_assoc]
  rfl

def Split (op : Bin) (c : Bit) := ∀ a b d, g op a b d = a+d+c

theorem split_run {op : Bin} {c : Bit} (h : Split op c) (x : Line) (n : ℕ) (i : ℤ) :
    run op x (2*(n+1)) (i-(n+1:ℕ)) = flow x (n+1) i+c := by
  induction n generalizing i with
  | zero =>
    change g op (x (i-1)) (x (i-1+1)) (x (i-1+1+1)) = _
    rw [h,show i-1+1+1=i+1 by omega]
    rfl
  | succ n ih =>
    rw [Nat.mul_succ,two,h]
    rw [show i-((n+1+1:ℕ):ℤ)=(i-1)-((n+1:ℕ):ℤ) by omega,ih,
        show i-1-((n+1:ℕ):ℤ)+2=(i+1)-((n+1:ℕ):ℤ) by omega,ih]
    change _ = Binary.next (flow x (n+1)) i+c
    rw [Binary.next]
    have aux (a b : Bit) : a+c+(b+c)=a+b := by
      rw [add_add_add_comm,double,add_zero]
    rw [aux]

theorem split_apex {op : Bin} {c : Bit} (h : Split op c) (x : Line) {r : ℕ} (hr : 0<r) :
    apex op r x=val r x+c := by
  cases r with
  | zero => omega
  | succ n =>
    rw [apex_eq]
    simpa [val] using split_run h x n 0

end VerifierLift.Binary
