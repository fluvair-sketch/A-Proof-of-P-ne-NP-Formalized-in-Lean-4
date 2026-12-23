import VBatch

/-! A uniform retraction. In particular equal physical schedules do
not hide the query word from unrestricted public input processing.
No parsing of the formula, search or access to a witness is needed. -/
namespace KnotRoundTrip.Next.Batch
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open Ports (Bits)
open scoped Classical
noncomputable section
variable {L : Language} {g : Bits → Bits}

def unmark (p : Bits) :=
  (List.range p.length).map (fun i => !Assignment.get p (Ports.slot (2+i)))
def decode (z : Bits) := pairFst ((unmark (pairSnd z)).drop 8)

theorem unmark_fp : unmark∈FP := by
  have i := (UnaryFn.const 2).add UnaryFn.index
  have j := ((UnaryFn.const 8).mul i).add (UnaryFn.const 4)
  have bit := (FPPred.getBit pairFst_mem_FP j).not
  obtain ⟨v,f,r⟩ := bit
  unfold unmark
  apply bitwise_mem_FP (UnaryFn.length id_mem_FP).mem_FP f
  intro z w
  refine congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr ?_)
  rw [←r]
  simp [Ports.slot,Assignment.get]

theorem decode_fp : decode∈FP :=
  mem_FP_comp (drop_mem_FP (mem_FP_comp pairSnd_mem_FP unmark_fp)
    (UnaryFn.const 8)) pairFst_mem_FP

theorem keep (p : Bits) {n : ℕ} (lt : p.length<n) (a : SixPorts.Role) :
    p <+: unmark (Ports.head a n p) := by
  have l : p.length≤(unmark (Ports.head a n p)).length := by
    rw [unmark,List.length_map,List.length_range,Ports.length,Ports.width];omega
  refine List.prefix_iff_getElem.mpr ⟨l,?_⟩
  intro i hi
  have d := (Ports.data (show Ports.head a n p <+: Ports.head a n p from List.prefix_rfl)
    (hi.trans lt)).1
  simp only [Ports.lane,zero_mul,zero_add,Ports.mark,hi,true_and] at d
  simp only [unmark,List.getElem_map,List.getElem_range,d]
  simp [Assignment.get,hi]

theorem recover (p : Prints L g) (z : Bits) (a : SixPorts.Role) :
    decode (packed (role g z a))=z := by
  obtain ⟨φ,src⟩ := source p z
  obtain ⟨s,e⟩ := keep (raw g z).2 src.short a
  rw [decode,packed,pairSnd_pair]
  change pairFst ((unmark (Ports.head a (Ports.limit (raw g z).1) (raw g z).2)).drop 8)=z
  rw [←e]
  change pairFst (((PanelFormula.candidate Pinned.switch++name z)++s).drop 8)=z
  rw [List.append_assoc,←PanelFormula.length_candidate Pinned.switch,List.drop_left]
  have sep : name z++s=pair z (true::s) := by simp [name,pair]
  rw [sep,pairFst_pair]

theorem one_to_one (p : Prints L g) (a : SixPorts.Role) :
    Function.Injective (fun z => (role g z a).2) := by
  intro x y e
  change (role g x a).2=(role g y a).2 at e
  have get (z) : pairFst ((unmark (role g z a).2).drop 8)=z := by
    simpa only [decode,packed,pairSnd_pair] using recover p z a
  exact (get x).symm.trans (by rw [e,get])

theorem up (p : Prints L g) (a : SixPorts.Role) (k : ℕ) :
    ∃ t, ∀ x y, PNP.TriangleSimulation.signature t x=PNP.TriangleSimulation.signature t y →
       view k (role g x a)=view k (role g y a) :=
  modulus (uniform p a) k

theorem down (p : Prints L g) (a : SixPorts.Role) (k : ℕ) :
    ∃ t, ∀ x y, view t (role g x a)=view t (role g y a) →
       PNP.TriangleSimulation.signature k x=PNP.TriangleSimulation.signature k y := by
  obtain ⟨t,h⟩ := modulus decode_fp k
  refine ⟨t,fun x y e => ?_⟩
  have f := h (packed (role g x a)) (packed (role g y a)) e
  rw [recover p,recover p] at f
  exact f

end
end KnotRoundTrip.Next.Batch
