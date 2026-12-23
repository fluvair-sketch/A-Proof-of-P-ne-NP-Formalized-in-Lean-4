import PickTemplate
import PickOptimal

/-! The full-board upper bound needs no lookup advice, not even
the fixed non-time part of a row. Emit it by a single FP program. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

open Coast.Native (readNatField decodeTrialBits nativeTrialDecodeState
  trialBitLength Writable initialAddr distinctB dangerB)
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNatBits_mem_FP)
theorem typed_frame {Q : Type} {state : ℕ → Option Q} {q : Q}
    (halt : state 1=some q) (l : 1<w) :
    ∃ m a v, decodeTrialBits (k:=2) w state (template w)=some (.forbid 0 m a v) ∧
      m.state=q ∧ distinctB a=true ∧ dangerB a v=true := by
  let row := template w
  have len : row.length=trialBitLength 2 w := size_template w
  obtain ⟨tag,t,ctrl⟩ := header l
  obtain ⟨addr,⟨j,snd⟩,v⟩ := active w l
  have d : distinctB (initialAddr (k:=2) w row)=true := by
    apply (Coast.Native.distinctB_correct _).mpr
    have e : initialAddr (k:=2) w row 0 ≠ initialAddr (k:=2) w row 1 := by
      rw [show row=template w from rfl,addr,snd]
      exact fun g => Writable.noConfusion g
    intro i j k
    fin_cases i <;> fin_cases j
    · rfl
    · exact (e k).elim
    · exact (e k.symm).elim
    rfl
  have known : state (readNatField row (2+w) w)=some q := by rw [ctrl,halt]
  change ∃ m a v,decodeTrialBits (k:=2) w state row=some (.forbid 0 m a v) ∧ _
  change readNatField row 0 2=2 at tag
  change readNatField row 2 w=0 at t
  simp only [decodeTrialBits,len,ne_eq,not_true_eq_false,ite_false,tag,known,Option.bind,t]
  refine ⟨_,_,_,rfl,rfl,d,?_⟩
  apply (Coast.Native.dangerB_correct _ _).mpr
  refine ⟨0,addr,?_⟩
  simp only [Coast.Native.rowIndex,Fin.val_zero,mul_zero,add_zero]
  change readNatField row (2+5*w+2*(w+1)) 2=1 at v
  rw [v];rfl

theorem issued (n : ℕ) : shell n (template (arity n)) := by
  have l : 1<arity n := lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) (room n)
  have halt : nativeTrialDecodeState (desc n) 1=some (desc n).toTM.qhalt := rfl
  obtain ⟨m,a,v,b,e⟩ := typed_frame halt l
  exact ⟨(size_template _).trans (shape _).symm,m,a,v,b,Nat.zero_le _,e⟩

theorem layout_fp {f : Bits → ℕ} (u : UnaryFn f) : (fun x => template (f x))∈FP := by
  have a := fixedNatBits_mem_FP u (UnaryFn.const 0)
  have b := fixedNatBits_mem_FP u (UnaryFn.const 1)
  have z := ((UnaryFn.const 3).mul u).replicate_mem_FP false
  have h := Cobham.appendFn_mem_FP
    (constFn_mem_FP [true]) (Cobham.appendFn_mem_FP b
      (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (Cobham.appendFn_mem_FP a
        (constFn_mem_FP trailer))))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true,false])
    (Cobham.appendFn_mem_FP a (Cobham.appendFn_mem_FP b (Cobham.appendFn_mem_FP z h)))

theorem template_fp : (fun x : Bits => template (arity x.length))∈FP := layout_fp clock
def respond (x : Bits) := fixedFrame x.length (template (arity x.length)) x
theorem respond_fp : respond∈FP := by
  have a := take_mem_FP template_fp (UnaryFn.const 2)
  have b := drop_mem_FP template_fp ((UnaryFn.const 2).add clock)
  have p := ((clock.sub (UnaryFn.const 1)).sub (UnaryFn.length id_mem_FP)).replicate_mem_FP false
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP a (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      (Cobham.appendFn_mem_FP id_mem_FP p))) b

open Elevator.Middle (col col_fp)
theorem from_public :
    (fun z => badge (col false z))∈FP ∧ (fun z => respond (col false z))∈FP ∧
    ∀ x, let z := Overall.compress (Overall.source x)
         page x.length∈Q ∧ col false z=x ∧
         fit x.length (badge (col false z)) ∧
         accepts (col false z) (respond (col false z)) ∧
         ∀ r, accepts (col false z) r → letters x.length r=x := by
  have a := mem_FP_comp (col_fp false) badges
  have b := mem_FP_comp (col_fp false) respond_fp
  refine ⟨a,b,fun x => ?_⟩
  dsimp only
  rw [Overall.hit,Overall.fixed,(Overall.actual _ _).1]
  exact ⟨admits _,rfl,(fixed_cost _).1,prints _ (issued _),fun _ p => returned p⟩

end
end KnotRoundTrip.Next.Shore.Pick
