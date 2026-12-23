import FourthThreshold
import FourthMiddle

/-! On the family of positive boards an observer can name the critical address from the complete current P board alone. A single original maximum resolves this threshold. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Thread (best candidate)
open BarrierRoundTrip.Positive (yes)
open Scope.Arity (frame)
def gate (z : W) := ones 9 ++ List.replicate (frame z-9) false
theorem gate_fp : gate∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP (ones 9))
    ((Scope.Arity.frame_fp.sub (UnaryFn.const 9)).replicate_mem_FP false)
theorem wide (z : W) : 9≤Shores.span (text z) := by
  have d : 4≤head.encode.length := by decide
  rw [Shores.span,text,board,CNF.encode_append,List.length_append];omega
theorem size (x : W) : frame (middle x)=Shores.span (input x) := Scope.Arity.frame_size _
theorem gate_size (x : W) : (gate (middle x)).length=Shores.span (input x) := by
  rw [gate,List.length_append,ones,List.length_replicate,List.length_replicate,size]
  have d : 9≤Shores.span (input x) := wide _
  omega
theorem above {x w : W} (h : candidate (input x) w) :
    gate (middle x) ≤ w ↔ target w := by
  rw [gate,size]
  exact cutoff (by rw [h.1];have d : 9≤Shores.span (input x) := wide _;omega)
theorem challenge (x : W) :
    yes (input x) (gate (middle x)) ↔ x∈SAT.language := by
  rw [←truth]
  constructor
  · rintro ⟨b,_,c,h⟩
    exact exits (z:=Tandem.middle x) c ((above (x:=x) c).mp h)
  intro p
  obtain ⟨v,k,t⟩ := enters p
  exact ⟨_,gate_size _,k,(above (x:=x) k).mpr t⟩
theorem peak (h : best (input x) w) : target w ↔ x∈SAT.language := by
  rw [←challenge,BarrierRoundTrip.Positive.accepts h,and_iff_right (gate_size x)]
  exact (above h.1).symm
theorem fast {A : W → W} (g : A∈FP) : FPPred (fun z => target (A z)) :=
  Board.eq_fp (take_mem_FP g (UnaryFn.const 9)) (constFn_mem_FP (ones 9))
def adequate (H : W → W) := ∀ x, best (input x) (H (middle x))
theorem exact_peak :
    (∃ H∈FP, adequate H) ↔ P=NP := by
  constructor
  · rintro ⟨H,f,h⟩
    have k := fast (mem_FP_comp first_fp f)
    exact SAT.NPHard_language.P_eq_NP_of_mem_P
      (k.of_iff (fun x => peak (x:=x) (h x))).mem_P
  intro eq
  obtain ⟨H,f,h⟩ := Scope.Arity.selected eq
  exact ⟨H,f,fun x => h (input x)⟩
theorem all :
    (∃ H∈FP, Scope.Arity.complete H) ↔ P=NP := by
  refine ⟨?_,Scope.Arity.selected⟩
  rintro ⟨H,t,k⟩
  exact exact_peak.mp ⟨H,t,fun x => k (input x)⟩

end
end KnotRoundTrip.Next.Fourth
