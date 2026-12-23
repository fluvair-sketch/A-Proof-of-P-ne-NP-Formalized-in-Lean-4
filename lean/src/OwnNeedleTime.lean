import OwnNeedleMain
import OwnNeedleMachinePrefix

/-! The abstract probe lower bound applies to every ordinary machine
implementing a row searcher. All selected words have the same input
length. Time includes the common public input. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Quant Slice
open scoped Classical
noncomputable section

variable {j k K : ℕ} {A : TM j} {x : Qualified A} {D : Finset ℕ}
  {base : Bits} {site : ℕ → ℕ} {G : ℕ → RawCircuit} {row : ℕ → Bits}
  {F : Bits → Bits} {U : ℕ → ℕ} (M : TM k)

def Ends (M : TM k) (p c y : Bits) (t : ℕ) :=
  ∃ f, M.reachesIn t (M.initCfg (pair p c)) f ∧ M.halted f ∧ f.output.HasOutput y

theorem real_time (h : Test A x D base site G row) (many : 2≤D.card)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (run : M.ComputesInTime F U) :
    let p := (family A).packet x
    ∃ t : ℕ → ℕ, (∀ i∈D, t i≤U (2*p.length+2+base.length) ∧
      Ends M p (encodedFamily G i) (row i) (t i)) ∧
      2≤(D.filter (fun i => 2*p.length+2+D.card≤t i)).card ∧
      (D.card-1)*(D.card+2)≤2*∑ i∈D, (t i-(2*p.length+3)) := by
  let p := (family A).packet x
  let c := encodedFamily G
  let P := skip M p
  choose f t time path stop out using fun i => run (pair p (c i))
  have depth (i) : P.depth (c i)=t i-(2*p.length+3) :=
    shifted_depth M p (path i) (stop i) (out i)
  have yes (i : ℕ) (l : i∈D) : F (pair p (c i))=row i :=
    h.locate (mandatory A x audit) i l
  have legal : solves P D c (wrong p G) := by
    intro i l
    exact ⟨_,_,skipped M p (path i) (stop i) (out i),(h.sole l _).mpr (yes i l)⟩
  obtain ⟨long,mean⟩ := h.price many legal
  refine ⟨t,fun i l => ?_,?_,?_⟩
  · have sz : (c i).length=base.length := (h.sizes i l).1
    have pay := time i
    rw [pair_length,sz] at pay
    have y := out i
    rw [yes i l] at y
    exact ⟨pay,f i,path i,stop i,y⟩
  · apply long.trans
    apply Finset.card_le_card
    intro i hit
    obtain ⟨ok,price⟩ := Finset.mem_filter.mp hit
    change D.card-1≤P.depth (c i) at price
    rw [depth] at price
    exact Finset.mem_filter.mpr ⟨ok,by change 2*p.length+2+D.card≤t i;omega⟩
  exact mean.trans_eq (congrArg (2*·) (Finset.sum_congr rfl (fun i _ => depth i)))

theorem cost (h : Test A x D base site G row) (many : 2≤D.card)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (run : M.ComputesInTime F U) :
    2*length A x+2+D.card≤U (2*length A x+2+base.length) := by
  obtain ⟨t,run,slow,_⟩ := real_time M h many audit run
  obtain ⟨i,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0<2) slow)
  obtain ⟨m,large⟩ := Finset.mem_filter.mp m
  exact large.trans (run i m).1

theorem from_wall (w : Wall A x K)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (run : M.ComputesInTime F U) :
    ∃ m d : ℕ, 2≤d ∧ (length A x)^3≤K*d ∧ d≤m ∧ m≤(length A x)^3 ∧
      2*length A x+2+d≤U (2*length A x+2+m) := by
  obtain ⟨_,b,_,_,_,n,l,h,s,a,_⟩ := w
  exact ⟨b.length,_,n,l,s,a,cost M h n audit run⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.real_time
#print axioms CoastlineQ.Own.Needle.from_wall
