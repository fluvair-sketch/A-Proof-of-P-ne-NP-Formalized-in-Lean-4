import LiftQuestions

/-! An explicit public 3-CNF for all the questions. At a fixed root
length, the entire formula is independent of the six slot contents
and of the question. The last required 1 is a sentinel excluding a
prematurely completed witness. -/
namespace Elevator
open Complexity LivePairs FixedTests SecondExchange
open BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open LiveFork (child Forced)
open scoped Classical
noncomputable section

def fits (z : W) := 2*z.length+2 ≤ tape z
def width (n : ℕ) := 4*(6+64*(n+1))+2
def query (F : ℕ → SAT.CNF) (z : W) (b : Spec) : Query :=
  ((F (pairFst z).length).encode,Stars.stem (frame b z))
def possible (z : W) (b : Spec) (d : Bool) :=
  ∃ i, ask b i=d ∧ yes (source z,slot i z)

theorem body (z : W) (b : Spec) (d c : Bool) :
    pair [] (extension b z d c) ∈ family ↔ c=true ∧ possible z b d := by
  obtain ⟨r,x,t,all⟩ := front b z d c
  simp only [family,Set.mem_ofPred_eq,pairSnd_pair,passes,r,x,t,all,possible]

theorem shape {z : W} (h : fits z) (b : Spec) :
    (request b z).length = 6+tape z := by
  unfold fits at h
  rw [request,List.length_append,List.length_ofFn,pad,pair_length,List.length_replicate]
  omega

theorem size {z : W} (h : fits z) (b : Spec) :
    (frame b z).length+2 = width (pairFst z).length := by
  rw [frame,BalancedBlock.length,shape h];rfl

def computableForm (F : ℕ → SAT.CNF) :=
  (fun z : W => (F (pairFst z).length).encode) ∈ FP

structure Building (F : ℕ → SAT.CNF) : Prop where
  poly : computableForm F
  three (n : ℕ) : (F n).Is3CNF
  room (n : ℕ) : 8+width n ≤ (F n).encode.length+1
  works {z : W} (h : fits z) (b : Spec) (d c : Bool) :
    Live (query F z b).1 ((query F z b).2++[d,c]) ↔ c=true ∧ possible z b d

theorem build : ∃ F, Building F := by
  obtain ⟨N,q,dec⟩ := AddressNormal.machine family_np
  let G := fun n => AddressNormal.program N q [] (width n)
  let F := fun n => Static.formula (G n) (width n)
  have widthP : UnaryFn (fun z : W => width (pairFst z).length) :=
    ((UnaryFn.const 4).mul ((UnaryFn.const 6).add tape_fp)).add (UnaryFn.const 2)
  have fp : (fun z : W => (G (pairFst z).length).encode) ∈ FP :=
    TapeCuts.free_fp N q (constFn_mem_FP (pair [] [])) widthP (by intro;unfold width;omega)
  refine ⟨F,Static.formula_fp fp widthP,fun _ => Static.three _ _,fun _ => Static.long _ _,?_⟩
  intro z h b d c
  let n := (pairFst z).length
  let u := extension b z d c
  have len : u.length=width n := by
    rw [show u=frame b z++[d,c] from rfl,List.length_append];exact size h b
  have small : width n ≤ (G n).encode.length := TapeCuts.address_fits _ _ _ _
  have e : TapeCuts.possible (G n) u ↔ pair [] u ∈ family := by
    have a := AddressNormal.arithmetic (q:=q) dec [] u
    rw [len] at a
    exact a
  have on : Stars.live (Static.pack (G n) (width n)) u ↔ c=true ∧ possible z b d :=
    (Stars.support _ _ small u len).trans (e.trans (body z b d c))
  have v := (Stars.fixed_length (G n) (width n) u).mpr len
  simp only [Stars.live,Stars.edge,v,true_and] at on
  simp only [Static.pack,pairFst_pair] at on
  change Live (Static.formula (G n) (width n)).encode
    ((PanelFormula.candidate Pinned.switch ++ frame b z)++[d,c]) ↔ _
  rw [List.append_assoc]
  exact on

namespace Building
variable {F : ℕ → SAT.CNF} (R : Building F)
include R
theorem fast (b : Spec) : (fun z => packed (query F z b)) ∈ FP :=
  mem_FP_pair R.poly (Cobham.appendFn_mem_FP (constFn_mem_FP _) (frame_fp b))

theorem longer {z : W} (h : fits z) (b : Spec) :
    (query F z b).2.length+2 ≤ (query F z b).1.length+1 := by
  have le := R.room (pairFst z).length
  change (Stars.stem (frame b z)).length+2 ≤ _
  rw [Stars.stem,List.length_append,PanelFormula.length_candidate,Nat.add_assoc,size h]
  exact le

theorem next {z : W} (h : fits z) (b : Spec) (d : Bool) :
    yes (child (query F z b) d) ↔ possible z b d := by
  let v := query F z b
  have l := R.longer h b
  have more : (v.2++[d]).length<v.1.length+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil,v];omega
  have test (c : Bool) : Live v.1 ((v.2++[d])++[c]) ↔ c=true ∧ possible z b d := by
    rw [List.append_assoc];exact R.works h _ _ _
  constructor
  · intro yesAt
    rcases SolverImage.children (x:=v.1) (p:=v.2++[d]) yesAt more with zero|one
    · exact ((test _).mp zero).2
    · exact ((test _).mp one).2
  · intro p
    obtain ⟨w,ok,e⟩ := (test true).mpr ⟨rfl,p⟩
    exact ⟨w,ok,(List.prefix_append _ _).trans e⟩

theorem fresh {z : W} (h : fits z) (b : Spec) :
    ¬SAT.ThreeSAT.Witness (query F z b).1 (query F z b).2 := by
  intro w
  have l := R.longer h b
  have u := SolverImage.extend_false w (by omega)
  have t := SolverImage.extend_false u (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
  rw [List.append_assoc] at t
  exact Bool.false_ne_true ((R.works h b false false).mp ⟨_,t,List.prefix_rfl⟩).1

theorem forced {z : W} (h : fits z) (i : Id)
    (soleAt : ∀ j, yes (source z,slot j z) ↔ j=i) (b : Spec) :
    Forced (query F z b) (ask b i) := by
  refine ⟨R.fresh h b,fun d => (R.next h b d).trans ?_⟩
  exact ⟨fun ⟨j,e,g⟩ => (soleAt j).mp g ▸ e.symm,
    fun e => ⟨i,e.symm,(soleAt i).mpr rfl⟩⟩

theorem row {q : Query} {a : SecondExchange.Board 5} {i : Id}
    (p : Legal q a) (one : sole q a i) (b : Spec) :
    Forced (query F (wire (packed q) a) b) (ask b i) := by
  apply R.forced (enough p)
  intro j
  rw [at_slot,source,wire,pairFst_pair,packed,pairFst_pair]
  exact one j
end Building

theorem physical (F : ℕ → SAT.CNF) {u v : W} (hu : fits u) (hv : fits v)
    (n : (pairFst u).length=(pairFst v).length) (a b : Spec) :
    EqualReturn.Physical (query F u a) (query F v b) := by
  have e : (request a u).length=(request b v).length := by rw [shape hu,shape hv,tape,tape,n]
  rw [query,query,n]
  exact EqualCode.board e _ _

end
end Elevator
#print axioms Elevator.build
#print axioms Elevator.Building.forced
#print axioms Elevator.physical
