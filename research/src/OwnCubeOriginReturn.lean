import OwnCubeOriginPort

/-! Recover a real return on the two-row interface, or
exponentially many distinct crossing memories even within a
single fibre of correct answers to the prefix by an ordinary
list chooser. Neither a core lookup nor a hidden index is used. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Feedback.Native (chooses)
open Needle (Memory sim offset)
open Pairs (Input Read)
open Bundle (stride)
namespace Query
variable {p : Bits} {n k r K : ℕ} {H F : Bits → Bits} {T : Finset Bits}
    {P : Pairs p n} {M : TM k} {U : ℕ → ℕ}
    (C : Boundary P M) (x y : Input n) (i : Fin n)

theorem Boundary.cost (run : M.ComputesInTime H U) :
    2*p.length+3+cutAt p n≤C.clock x ∧
    ∃ l≥cutAt p n, Read M p (payload P x i) (C.clock x) l := by
  obtain ⟨_,live,high⟩ := C.first x i
  have nz : 0<cutAt p n := by unfold cutAt startAt;omega
  refine ⟨?_,_,high,Pairs.real_read run live (nz.trans_le high)⟩
  have slow := Needle.speed M p (payload P x i) (C.clock x)
  change cutAt p n≤offset p ((sim M p).state (payload P x i) (C.clock x)).pos at high
  rw [offset,delimit_length] at high
  omega

def Again (C : Boundary P M) (x y : Input n) (i : Fin n) (r : ℕ) :=
  ∃ d l, (n-r)*Shore.width p<d ∧ startAt n≤l ∧ l<startAt n+r*Shore.width p ∧
    (payload P x i)[l]?≠(payload P y i)[l]? ∧
    Read M p (payload P x i) (C.clock x+d) l ∧ Read M p (payload P y i) (C.clock y+d) l

theorem Boundary.return_at (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (gives : Gives H) (run : M.ComputesInTime H U)
    (same : C.record x=C.record y) (diff : x i≠y i) (le : r≤n)
    (past : ∀ l, (payload P x i)[l]?≠(payload P y i)[l]? → l<startAt n+r*Shore.width p) :
    Again C x y i r := by
  let X := payload P x i
  let Y := payload P y i
  have memory := (C.known x i).trans (same.trans (C.known y i).symm)
  obtain ⟨_,first⟩ := halt P x i run
  obtain ⟨_,last⟩ := halt P y i run
  have conflict : result P x i H≠result P y i H := fun e =>
    diff (different P x y i i valid no gives e).2
  obtain ⟨d,_,_,_,twin,live,_,bad⟩ :=
    History.back (C.first x i) memory (ending P x y i) first last conflict
  let l := (sim M p).ask ((sim M p).state X (C.clock x+d))
  have place : startAt n≤l := location P x y i bad
  have early : l<startAt n+r*Shore.width p := past _ bad
  have nz : 0<l := lt_of_lt_of_le (by unfold startAt;omega) place
  refine ⟨d,l,?_,place,early,bad,Pairs.real_read run live nz,?_⟩
  · have drift := Pairs.go_back M p X (C.clock x) d
    have start : cutAt p n≤offset p ((sim M p).state X (C.clock x)).pos := (C.first x i).2.2
    have eq : l = offset p ((sim M p).state X (C.clock x+d)).pos := rfl
    have total : (n-r)*Shore.width p+r*Shore.width p=n*Shore.width p := by
      rw [←Nat.add_mul,Nat.sub_add_cancel le]
    unfold cutAt at start
    rw [offset,delimit_length] at start eq
    omega
  have sameRead : l=(sim M p).ask ((sim M p).state Y (C.clock y+d)) :=
    congrArg (sim M p).ask twin
  have other : (sim M p).answer Y (C.clock y+d)=none := by
    rw [Needle.Probe.answer,←twin];exact live
  rw [sameRead]
  exact Pairs.real_read run other (nz.trans_eq sameRead)

def Physical (C : Boundary P M) (F H : Bits → Bits) (T : Finset Bits) (K : ℕ) :=
  ∃ S : Finset (Input n), ∃ c, p.length^6≤20*K*(n/2-stride p) ∧
    2^(n/2-stride p)≤S.card ∧ Pairs.Uniform P F T S c ∧
    (Set.InjOn C.record ↑S ∨
      ∃ x∈S, ∃ y∈S, ∃ i, x i≠y i ∧ C.record x=C.record y ∧
        P.now F x=P.now F y ∧ result P x i H≠result P y i H ∧
        Again C x y i (n/2) ∧
        ∃ d l, p.length^7<10*K*d ∧ Read M p (payload P x i) (C.clock x+d) l)

theorem Boundary.physical (pos : 0<K) (rates : Rates p K n)
    (valid : p∈Shore.dom) (core : Core p T) (choice : chooses F)
    (gives : Gives H) (run : M.ComputesInTime H U) : Physical C F H T K := by
  have le : n/2≤n := Nat.div_le_self ..
  obtain ⟨S,c,sz,same,tails⟩ := P.fibre core choice rates.fee.le le
  refine ⟨S,c,rates.states,sz,same,?_⟩
  by_cases inj : Set.InjOn C.record ↑S
  · exact .inl inj
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨x,inX,y,inY,memory,ne⟩ := inj
  obtain ⟨i,bit,_⟩ := same.2 x inX y inY ne
  have no := Drop.negative core
  have again : Again C x y i (n/2) := by
    apply C.return_at x y i valid no gives run memory bit le
    obtain ⟨a,rfl⟩ := tails x inX
    obtain ⟨b,rfl⟩ := tails y inY
    exact fun _ bad => changed P le a b i bad
  refine .inr ⟨x,inX,y,inY,i,bit,memory,((same.1 x inX).1.trans (same.1 y inY).1.symm),
    fun eq => bit (different P x y i i valid no gives eq).2,again,?_⟩
  obtain ⟨d,l,high,_,_,_,read,_⟩ := again
  exact ⟨d,l,rates.travel.trans_lt (Nat.mul_lt_mul_of_pos_left high (by positivity)),read⟩

end Query

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.Boundary.cost
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.Boundary.return_at
#print axioms CoastlineQ.Own.Cube.OriginCut.Query.Boundary.physical
