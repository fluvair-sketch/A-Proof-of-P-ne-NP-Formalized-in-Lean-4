import VLDuoPlan

/-!
Actual factors. The unmodified part loses two rows if the error
sum is locked, and three otherwise. Two outer products complete
the two paid matrices with separately controlled heights.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open PNP Replay Residue Fraction Matrix
open Signal (I w)
variable {q t d h : ℕ}

def initial (o : Bool) : Square 6 :=
  1-vecMulVec w (e 0)-vecMulVec (axis o) (rho o)
def partialCore (o : Bool) := initial o-edge 3 3
def block (locked o : Bool) := if locked then initial o else partialCore o
def active (locked : Bool) (q : ℕ) := if locked then w else Signal.tilt q
def basisRow (locked : Bool) (q : ℕ) : Vec 6 :=
  if locked then e 0 else e 0+tiny q • e 3

theorem core0 (o : Bool) : Clear 0 (initial o) :=
  (unit_clear.minus (dyad Signal.whole (integer 0))).minus (dyad (axis0 o) (rho0 o))

theorem low (o : Bool) : Clear 0 (partialCore o) :=
  (core0 o).minus (dyad (integer _) (integer _))

theorem core_cost (o : Bool) (q : ℕ) : quote q (initial o) (q*62) := by
  cases o
  · have h : ∀ i∈({0,1}:Finset I), initial false i=0 := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> funext j <;>
        norm_num [initial,Matrix.one_apply,vecMulVec_apply,axis,rho,Signal.w,Fraction.e]
      split_ifs <;> norm_num
    have r := Signal.restricted h
    rw [show ({0,1}:Finset I).card=2 by decide] at r
    exact exact_quote (r:=62) (core0 false) r q
  · exact Signal.old_price q

theorem free_cost (o : Bool) (q : ℕ) : quote q (partialCore o) (q*61) := by
  cases o
  · have h : ∀ i∈({0,1,3}:Finset I), partialCore false i=0 := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> funext j <;>
        norm_num [partialCore,edge,initial,Matrix.one_apply,vecMulVec_apply,axis,rho,Signal.w,Fraction.e]
      split_ifs <;> norm_num
    have r := Signal.restricted h
    rw [show ({0,1,3}:Finset I).card=3 by decide] at r
    exact exact_quote (r:=61) (low false) r q
  · exact Signal.core_price q

theorem active0 (l : Bool) (q : ℕ) : height 0 (active l q) := by
  cases l
  · exact Signal.tilt_height q
  · exact Signal.whole

theorem row_height (l : Bool) (q : ℕ) : height q (basisRow l q) := by
  have a : height q (e (0:I)) := (integer _).raise (Nat.zero_le _)
  cases l
  · exact a.add ((integer _).divide _)
  · exact a

theorem row_low : height 0 (basisRow true q) := integer 0

namespace Plan
variable (p : Plan q t d h)

def leftCol (l : Bool) := p.beta • active l q-alpha p.mode d • axis p.mode
def leftRow (l : Bool) := lambda p.mode h • basisRow l q-rho p.mode
def rightCol (l : Bool) := active l q+lambda p.mode h • axis p.mode
def rightRow (l : Bool) := alpha p.mode d • basisRow l q+p.beta • rho p.mode
def X (l : Bool) := block l p.mode+vecMulVec (p.leftCol l) (p.leftRow l)
def Y (l : Bool) := vecMulVec (p.rightCol l) (p.rightRow l)

theorem algebra (l : Bool) :
    p.X l+p.Y l = block l p.mode + vecMulVec (active l q) (basisRow l q) +
      vecMulVec (axis p.mode) (rho p.mode) := by
  ext i j
  simp only [X,Y,leftCol,leftRow,rightCol,rightRow,Matrix.add_apply,
    vecMulVec_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have z := congrArg (fun y : ℝ => y*(active l q i*basisRow l q j+
      axis p.mode i*rho p.mode j)) p.relation
  linarith only [z]

theorem sum_locked : p.X true+p.Y true=1 := by
  rw [p.algebra]
  change initial p.mode+vecMulVec w (e 0)+vecMulVec (axis p.mode) (rho p.mode)=_
  unfold initial;abel

theorem sum_free : p.X false+p.Y false+Signal.G q+Signal.L q=1 := by
  rw [p.algebra]
  ext i j
  simp only [block,partialCore,initial,active,basisRow,Bool.false_eq_true,ite_false,
    Signal.tilt,Signal.G,Signal.L,edge,vecMulVec_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have a : (2:ℝ)^q*tiny q*(e (3:I) i*e (3:I) j)=1*(e (3:I) i*e (3:I) j) := by rw [cancel]
  linarith only [a]

end Plan
end
end VerifierLift.Duo
