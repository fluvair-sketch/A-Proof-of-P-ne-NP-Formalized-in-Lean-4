import OriginPopulation
import OriginSuffix

/-! An almost-everywhere, absolute error lower bound for ordinary fan-in-two circuits and the single fixed E language. This is not a positive error fraction. The free suffix and the dummy address account for different disjointness factors. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {d m n g : ℕ}

theorem allowance_for_gates (p : 0<d) (a : 6*d+3≤n) (b : m≤16*n+48)
    (cheap : g ≤ 2^(m/(32*d))) :
    g+4≤rate d n := by
  let r := m/(32*d)
  have z : r+3≤n/d := by
    apply (Nat.le_div_iff_mul_le p).mpr
    have q : r*(32*d)≤m := Nat.div_mul_le_self .. 
    rw [show r*(32*d)=32*(r*d) by ring] at q
    rw [Nat.add_mul];omega
  have t : 1≤2^r := Nat.two_pow_pos _
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) z)
  rw [pow_add]
  change g≤2^r at cheap
  omega

def manyErrors (L : Language) (k : ℕ) :=
  ∃ d H : ℕ, 0<d ∧ ∀ m≥H, ∀ [NeZero m] (v : ℕ) (F : Circuit Basis.andOr2 m 1 v),
    F.size≤2^(m/(32*d)) →
    let n := (m-33)/16
    2^(3*n+3-n/k+n/d) < (falseSet L F).card

theorem all_lengths (collapse : Complexity.P=Complexity.NP) (k : ℕ) (p : 0<k) :
    manyErrors TraceEval.Whole k := by
  obtain ⟨j,M,T,c,h,H,a⟩ := wide_fixed collapse p
  let d := 2*c+1
  have u : 2*c<d := Nat.lt_succ_self _
  obtain ⟨J,w⟩ := uniform_errors h u
  refine ⟨d,16*(H+J+6*d+3)+33,by omega,fun m l _ v F cheap => ?_⟩
  let n := (m-33)/16
  let r : Fin 16 := ⟨(m-33)%16,by omega⟩
  have eq : m=16*n+33+r.val := by unfold n r;dsimp;omega
  have big : H+J+6*d+3≤n := by unfold n;omega
  have room := a n (by omega)
  have g := allowance_for_gates (by omega : 0<d) (by omega : 6*d+3≤n) (by omega : m≤16*n+48) cheap
  have b := population (M:=M) (T:=T) r eq (fun y q => by
    obtain ⟨x,e,len,_,s⟩ := (w n (by omega)).2 y q
    exact ⟨x,e,len,s⟩) F g
  let V := spare M T n+(2*n+3)
  have z : 3*n+3-n/k≤V := by unfold V;omega
  apply lt_of_lt_of_le _ b
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_right z (n/d)))
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (rate d n)) (Nat.two_pow_pos _)

theorem alternative :
    TracePrice.singleExp TraceEval.Whole ∧
    (Complexity.P≠Complexity.NP ∨ ∀ k, 0<k → manyErrors TraceEval.Whole k) := by
  refine ⟨TracePrice.upper,?_⟩
  by_cases h : Complexity.P=Complexity.NP
  · exact .inr (all_lengths h)
  exact .inl h

end
end CoastlineQ.Own.Origin
