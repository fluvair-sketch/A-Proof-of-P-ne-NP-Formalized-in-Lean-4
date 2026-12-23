import CrossingOptimize
import CrossingView
import CrossingThreshold

/-! One optimizer for the vertical minimum inside each exact horizontal context. Its only data are the common observed prefix and the length. Every remaining completion uses the same target length, so minimizing the pair minimizes the actual code length. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety
open BarrierRoundTrip
open Elevator.Third hiding Bits

def offer (s v : Bits) := canonicalCircuitPair v ∧
  consistent s (pairFst v) ∧ Full (pairFst v) (pairSnd v)
def best (M : TM j) (x : Bits) (t : ℕ) (v : Bits) :=
  canonicalCircuitPair v ∧ (pairFst v).length=x.length ∧
  samePast M x (pairFst v) t ∧ Full (pairFst v) (pairSnd v) ∧
  (pairSnd v).length=price M x t

theorem offerFP (e : Complexity.P=Complexity.NP) : pairLang offer∈Complexity.P := by
  have s := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have n := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have y := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have a := FPPred.eq (UnaryFn.length y) (UnaryFn.length n)
  have b := Board.eq_fp (take_mem_FP y (UnaryFn.length s)) s
  have full : FPPred (fun z => z∈valid) := exists_decisionFn_of_mem_P (level e)
  have u := (canonicalCircuitPair_FP.comp pairSnd_mem_FP).and ((a.and b).and
    (full.comp pairSnd_mem_FP))
  apply FPPred.mem_P
  refine (canonicalCircuitPair_FP.and u).of_iff fun v => ?_
  change canonicalCircuitPair v ∧ offer (pairFst v) (pairSnd v) ↔ _
  refine ⟨fun q => ⟨_,_,q.1,q.2⟩,?_⟩
  rintro ⟨x,y,rfl,r⟩
  simp only [canonicalCircuitPair,pairFst_pair,pairSnd_pair,true_and]
  exact r

theorem at_context (M : TM j) (x y c : Bits) (t : ℕ) :
    offer (state M x t) (pair y c) ↔
      y.length=x.length ∧ samePast M x y t ∧ Full y c := by
  simp only [offer,canonicalCircuitPair,pairFst_pair,pairSnd_pair,true_and,live,and_assoc]

theorem precise (v : Bits) (m : Minimum offer (state M x t) v) :
    best M x t v := by
  obtain ⟨⟨g,h,k⟩,d⟩ := m
  obtain ⟨b,u⟩ := (live ..).mp h
  have p := smaller (M:=M) (x:=x) (t:=t) (b:=(pairSnd v).length) ⟨_,b,u,_,k,le_rfl⟩
  refine ⟨g,b,u,k,le_antisymm ?_ p⟩
  have own : feasible M x t (price M x t) := by
    have e : ∃ q, feasible M x t q := ⟨_,_,b,u,_,k,le_rfl⟩
    rw [price,dite_eq_left e]
    exact Nat.find_spec e
  obtain ⟨y,r,s,c,f,l⟩ := own
  have w := d _ ((at_context M x y c t).mpr ⟨r,s,f⟩)
  rw [pair_length,r] at w
  have t' : v.length=2*x.length+2+(pairSnd v).length :=
    (congrArg List.length (show v=pair (pairFst v) (pairSnd v) from g)).trans
      (by rw [pair_length,b])
  omega

theorem reader (e : Complexity.P=Complexity.NP) {F : Bits → Bits} (cheap : F∈FP) :
    ∃ J∈FP, ∀ (j : ℕ) (M : TM j) (x : Bits), Full x (F x) →
      ∀ t, best M x t (J (state M x t)) := by
  obtain ⟨q,g⟩ := Cobham.output_length_poly_of_mem_FP cheap
  let w := Polynomial.C 2*Polynomial.X+Polynomial.C 2+q
  obtain ⟨J,p,r⟩ := optimize e (offerFP e) w
  refine ⟨J,p,fun j M x h t => precise _ (r _ (pair x (F x)) ((at_context ..).mpr ?_) ?_)⟩
  · exact ⟨rfl,fun _ _ => rfl,h⟩
  apply le_trans _ (polynomial_eval_mono_nat w (measured M x t).2)
  simp only [w,pair_length,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_left (g x) _

end
end KnotRoundTrip.Next.Crossing
