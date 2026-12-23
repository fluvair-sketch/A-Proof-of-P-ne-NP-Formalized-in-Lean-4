import OwnGridGuard
import OwnExponents

/-! Remove the binary length factor in the source runtime.
The price is a bound on an actual absolute-address raw code. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {j t : ℕ} (A : TM j) (x : Qualified A)

def price (u p : ℕ) := coeff (scaleCost (machine A) u p) j

theorem actual {cf : Cfg j A.Q} {u p : ℕ} (active : A.qstart≠A.qhalt)
    (rep : Motion.Repeats (Physical.model A).predict u p) (start : u≤length A x)
    (r : A.reachesIn t (A.initCfg ((family A).packet x)) cf) (h : A.halted cf) :
    ∃ C : RawCircuit, C.WellFormed (width (packet A x).w) ∧
      C.encode.length≤(price A u p*(length A x+t+1))^2 ∧
      ∀ z∈rows (packet A x), clears (machine A) (packet A x).w (packet A x).d
        (packet A x).cfg (packet A x).state C z := by
  obtain ⟨T,bound,d,path,halt,count,small⟩ := Physical.run A x active r h
  obtain ⟨hit,pos,room⟩ := Physical.precise A x path small (Charge.pos ..)
  let n := length A x
  let w := (packet A x).w
  let b := half j n t w
  have l : b≤w := min_le_left _ _
  obtain ⟨time,head,deep,size⟩ := time_fits (j:=j) (t:=t) (Size.clock A x) bound hit
  have neg := (Own.legal A x).2
  obtain ⟨_,_,g,a,no⟩ := neg.trace
  have yes : d.output.cells 1≠Γ.one := by
    rw [Truth.unique path g halt a]
    exact no
  obtain ⟨C,wf,c,pass⟩ := issue (P:=packet A x) (Physical.correct A) rep path halt yes
    (Physical.marked A x) room pos (Size.initial A x) (Size.spare A x)
    neg.stateFits hit head l time (start.trans deep.le)
  have bill := invoice (j:=j) (n:=n) (t:=t) (k:=scaleCost (machine A) u p)
    (Size.clock A x) size (min_le_left (Charge.span j n t) (2^w-1)) count c
  exact ⟨C,wf,(RawCircuit.encode_length_le _ _ C rfl wf.2).trans bill,pass⟩

theorem lower (active : A.qstart≠A.qhalt) :
    ∃ K N : ℕ, 0<K ∧ ∀ x : Qualified A, N≤length A x → ∀ t cf,
      A.reachesIn t (A.initCfg ((family A).packet x)) cf → A.halted cf →
        Size.width (length A x)<K*t := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  let K := price A u p
  have pos : 0<K := by unfold K price coeff;positivity
  refine ⟨3*K,max u ((3*K+1)^2),by omega,fun x big t cf r h => ?_⟩
  obtain ⟨start,room⟩ := max_le_iff.mp big
  obtain ⟨C,w,b,g⟩ := actual A x active rep start r h
  apply absorb room
  apply lt_of_not_ge
  intro small
  exact no_guard A x ⟨C,⟨w,b.trans ((Nat.pow_le_pow_left small 2).trans (Size.square _))⟩,g⟩

open Cylinder

def strict (K n : ℕ) (z : Bits) :=
  ∀ t f, A.reachesIn t (A.initCfg z) f → A.halted f → correct A z f → Size.width n<K*t

theorem pages (active : A.qstart≠A.qhalt) :
    ∃ K N H, 0<K ∧ ∀ pad≥H, N≤(Shore.page A pad).length →
      strict A K (Shore.page A pad).length (Shore.page A pad) := by
  obtain ⟨K,N,pos,lower⟩ := Plain.lower A active
  obtain ⟨H,q⟩ := Qualify.local_run A
  refine ⟨K,N,H,pos,fun pad large n t f r h ok => ?_⟩
  rcases le_or_gt t ((Shore.page A pad).length^2) with fast|slow
  · exact lower ⟨pad,q pad large t f fast r h ok⟩ n t f r h
  have scale : Size.width (Shore.page A pad).length≤(Shore.page A pad).length^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)
  exact (scale.trans_lt slow).trans_le (Nat.le_mul_of_pos_left _ pos)

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.actual
#print axioms CoastlineQ.Own.Plain.lower
#print axioms CoastlineQ.Own.Plain.pages
