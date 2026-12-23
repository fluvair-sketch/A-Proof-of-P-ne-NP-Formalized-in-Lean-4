import RingFibre

/-!
One uniform compilation y ↦ G(y) for the whole circuit.
A labelled physical address is [side,row₀,row₁,0] followed by
the self-delimiting original address.  Every choice, including
the orientation, is made on the SAME new 3-CNF.  The compiler is
never given membership of either sheet, or a missing address.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Port := Middle.Slot
def key (a : W) (b : Bool) (s : Port) := [b,s.1,s.2,false]++pair a []
def tail (t : W) := pairFst (t.drop 4)
def width (y : W) := 2*(pairSnd y).length+6
def atBit (t : W) (i : ℕ) := t[i]?.getD false
def validRecord (y t w : W) :=
  Static.valid y (tail t) ∧ path y (tail t) w ∧
  phase w=atBit t 0 ∧ (atBit t 1=atBit t 0 ∨ atBit t 2=atBit t 0)
def request : Language := {x | ∃ w, validRecord (pairFst x) (pairSnd x) w}

theorem key_identifies (a : W) (b : Bool) (s : Port) :
    tail (key a b s)=a ∧ atBit (key a b s) 0=b ∧ atBit (key a b s) 1=s.1 ∧
    atBit (key a b s) 2=s.2 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  exact pairFst_pair _ _

theorem width_of {y a : W} (s : Static.valid y a) (b : Bool) (z : Port) :
    (key a b z).length=width y := by
  rw [key,List.length_append,pair_length,width,Stars.address_length (show Stars.vertex y a from s.1)]
  simp only [List.length_cons,List.length_nil];omega

theorem key_fp (b : Bool) (z : Port) : (fun a => key a b z)∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (mem_FP_pair id_mem_FP (constFn_mem_FP _))
theorem tail_fp : tail∈FP :=
  mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 4)) pairFst_mem_FP

theorem phase_fp {f : W → W} (hf : f∈FP) : FPPred (fun z => phase (f z)=true) :=
  (Board.eq_fp (take_mem_FP hf (UnaryFn.const 8)) (constFn_mem_FP Pinned.easy)).not.of_iff
    fun z => by rw [phase,decide_eq_true_eq]

theorem equal_flags {f g : W → Bool}
    (p : FPPred (fun z => f z=true)) (q : FPPred (fun z => g z=true)) :
    FPPred (fun z => f z=g z) := by
  refine ((p.and q).or (p.not.and q.not)).of_iff fun z => ?_
  cases f z <;> cases g z <;> decide

theorem path_fp {y a w : W → W} (hy : y∈FP) (ha : a∈FP) (hw : w∈FP) :
    FPPred (fun z => path (y z) (a z) (w z)) := by
  unfold path
  exact BarrierRoundTrip.Context.finite_any fun i => BarrierRoundTrip.Context.finite_any
    fun j => Board.ext_fp (mem_FP_comp hy pairFst_mem_FP) (Static.entry_fp ha i j) hw

theorem record_fp {y t w : W → W} (hy : y∈FP) (ht : t∈FP) (hw : w∈FP) :
    FPPred (fun z => validRecord (y z) (t z) (w z)) := by
  have a := mem_FP_comp ht tail_fp
  have f (i : ℕ) : FPPred (fun z => atBit (t z) i=true) :=
    FPPred.getBit ht (UnaryFn.const i)
  exact (Static.valid_fp hy a).and ((path_fp hy a hw).and
    ((equal_flags (phase_fp hw) (f 0)).and
      ((equal_flags (f 1) (f 0)).or (equal_flags (f 2) (f 0)))))

theorem request_np : request∈NP := by
  let V : Language := {z | validRecord (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}
  have p : V∈P := FPPred.mem_P (record_fp
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
  apply mem_NP_of_linear_witness p
  intro z
  simp only [V,request,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  refine ⟨fun ⟨w,h⟩ => ⟨w,?_,h⟩,fun ⟨w,_,h⟩ => ⟨w,h⟩⟩
  obtain ⟨_,_,ok,_⟩ := h.2.1
  exact (SAT.ThreeSAT.witness_length_le _ _ ok).trans
    (Nat.succ_le_succ ((pairFst_length_le _).trans (pairFst_length_le z)))

theorem request_at (y a : W) (b : Bool) (z : Port) :
    pair y (key a b z)∈request ↔ Static.valid y a ∧ seen y a b ∧ z≠Middle.lost b := by
  have d : ∀ s : Port, ∀ t : Bool, s.1=t ∨ s.2=t ↔ s≠Middle.lost t := by decide
  obtain ⟨o,p,q,r⟩ := key_identifies a b z
  simp only [request,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,validRecord,o,p,q,r,d]
  exact ⟨fun ⟨w,h,v,e,n⟩ => ⟨h,⟨w,v,e⟩,n⟩,
    fun ⟨h,⟨w,v,e⟩,n⟩ => ⟨w,h,v,e,n⟩⟩

structure Compile (G : W → W) : Prop where
  fp : G∈FP
  linked (y : W) : Shores.linked (G y)
  size (y t : W) : Stars.vertex (G y) t ↔ t.length=width y
  works (y t : W) : Stars.vertex (G y) t → (Stars.live (G y) t ↔ pair y t∈request)

theorem build : ∃ G, Compile G := by
  have w : UnaryFn width :=
    ((UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP)).add (UnaryFn.const 6)
  obtain ⟨G,f,p⟩ := Shores.free_family request_np w
    (fun _ => by unfold width;omega) (fun _ => by unfold width;omega)
  exact ⟨G,f,fun y => (p y).1,fun y => (p y).2.1,fun y => (p y).2.2⟩

variable {G : W → W} {y a : W} (g : Compile G) (s : Static.valid y a)
include g s
theorem located (b : Bool) (z : Port) : Stars.vertex (G y) (key a b z) :=
  (g.size _ _).mpr (width_of s b z)

theorem physical (b : Bool) (z : Port) :
    Stars.live (G y) (key a b z) ↔ seen y a b ∧ z≠Middle.lost b := by
  rw [g.works _ _ (located g s _ _),request_at,and_iff_right s]

theorem actual_port (b : Bool) (z : Port) (i : Weave.OddCube.Corner) :
    (∃ w, Plain.routed (G y) (key a b z) i i w) ↔ seen y a b ∧ z≠Middle.lost b :=
  (Return.second_iff (g.linked _) _ i).trans (physical g s b z)

end
end Elevator.Circuit
#print axioms Elevator.Circuit.request_np
#print axioms Elevator.Circuit.build
#print axioms Elevator.Circuit.actual_port
