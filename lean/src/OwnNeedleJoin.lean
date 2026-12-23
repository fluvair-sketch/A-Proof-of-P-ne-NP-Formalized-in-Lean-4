import OwnNeedleMain
import OwnSweepMain

/-! The same original page carries the horizontal query family.
For a global P decider for Q, this holds on a public cylinder at
every large length. For the other search, it holds on the exact
same pages as the synchronized rewind and the two writer states. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)

def Dense (K : ℕ) :=
  ∃ N, ∀ n≥N,
    (Cylinder.block A n).card*2^Cylinder.overhead A=(2:ℕ)^n ∧
    ∀ z∈Cylinder.block A n, z.length=n ∧ z∉Shore.Q ∧
      ∃ x : Qualified A, (family A).packet x=z ∧ Wall A x K

set_option maxHeartbeats 600000 in
theorem dense {U : ℕ → ℕ} {a : ℕ} (run : A.DecidesInTime Shore.Q U) (time : BigO U (·^a)) :
    ∃ K, 0<K ∧ Dense A K := by
  obtain ⟨K,N,p,cut⟩ := main A (Cylinder.alive A run)
  obtain ⟨b,r⟩ := Shore.cofinal run time
  obtain ⟨M,u⟩ := Cylinder.each A b
  refine ⟨K,p,max M N,fun n l => ?_⟩
  obtain ⟨i,k⟩ := max_le_iff.mp l
  obtain ⟨large,take⟩ := u n i
  obtain ⟨sub,_,mass⟩ := Cylinder.fraction A n large
  refine ⟨mass.trans (Cylinder.card n),fun z h => ?_⟩
  have len := (Coast.Native.words_iff n z).mp (sub h)
  obtain ⟨pad,lo,rfl⟩ := take z h
  have real : Shore.real A pad := (r pad lo).1
  let x : Qualified A := ⟨pad,real⟩
  have fits : N≤length A x := k.trans_eq len.symm
  exact ⟨len,Shore.no (A:=A) (pad:=pad) real,x,rfl,cut x fits⟩

theorem collapse (eq : Complexity.P=Complexity.NP) :
    ∃ (k : ℕ) (A : TM k) (T : ℕ → ℕ) (a K : ℕ) (F : Bits → Bits),
      A.DecidesInTime Shore.Q T ∧ BigO T (·^a) ∧ 0<K ∧ Dense A K ∧
      F∈FP ∧ Coast.uniformRow Shore.dom Shore.body Shore.width F := by
  have fast := NativeSafety.compact_SigmaP_two_in_P_under_collapse eq Shore.in_level
  obtain ⟨a,k,M,T,run,bound⟩ := Set.mem_iUnion.mp fast
  obtain ⟨K,p,h⟩ := dense M run bound
  obtain ⟨_,F,e,ok⟩ := Shore.solutions eq
  exact ⟨k,M,T,a,K,F,run,bound,p,h,e,ok⟩

open RealAuthor (sourceMachine)

def Simultaneous (M : TM j) (T : ℕ → ℕ) (c K : ℕ) :=
  let A := sourceMachine M
  let mask := Menu.pin (RealAuthor.fixed M).val
  let number := (SweepReal.ctrl M true).val
  ∃ N, ∀ n≥N, 2^(n/(4*c))<T n ∧ T n≤Sweep.span (j+2) (T n) ∧ T n≤2^(n/128) ∧
    3*n/4≤Sweep.spare A T mask number n ∧ Function.Injective (Sweep.inputAt A T mask number n) ∧
    ∀ y : Bits, y.length=Sweep.spare A T mask number n →
    ∃ x : Qualified A, (family A).packet x=Sweep.inputAt A T mask number n y ∧
      Sweep.PacketResult M x T n c ∧ Wall A x K

theorem joint (eq : Complexity.P=Complexity.NP) :
    ∃ (k : ℕ) (M : TM k) (T : ℕ → ℕ) (c K : ℕ),
      Sweep.Ready M T c ∧ 0<K ∧ Simultaneous M T c K := by
  obtain ⟨k,M,T,c,r,h⟩ := Sweep.main eq
  obtain ⟨K,N,p,wall⟩ := main (sourceMachine M) r.2.norm.1
  obtain ⟨H,full⟩ := h
  refine ⟨k,M,T,c,K,r,p,max H N,fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨t,u,v,w,f,g⟩ := full n a
  refine ⟨t,u,v,w,f,fun y len => ?_⟩
  obtain ⟨x,packet,yes⟩ := g y len
  exact ⟨x,packet,yes,wall x (b.trans_eq yes.1.size.symm)⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.dense
#print axioms CoastlineQ.Own.Needle.collapse
#print axioms CoastlineQ.Own.Needle.joint
