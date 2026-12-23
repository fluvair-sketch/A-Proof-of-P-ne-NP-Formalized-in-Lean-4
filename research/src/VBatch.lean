import HJoint
import DirectionUpper

/-! One fixed 3-CNF per length for an arbitrary binary NP relation.
The raw K15 root is selected before the length-n input, even when both
possible children are dead. The indicator of absence is its K15 value. -/
namespace KnotRoundTrip.Next.Batch
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open Ports (Bits)
open scoped Classical
noncomputable section

def key (z : Bits) := List.replicate z.length true
def name (z : Bits) := pair z [true]
def token (z : Bits) (b : Bool) := pair z [true,b]
def size (x : Bits) := 2*x.length+4
def pre (z : Bits) := Stars.stem (name z)
def raw (g : Bits → Bits) (z : Bits) : Query := (pairFst (g (key z)),pre z)

theorem key_fp : key∈FP := (UnaryFn.length id_mem_FP).mem_FP
theorem pre_fp : pre∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (mem_FP_pair id_mem_FP (constFn_mem_FP [true]))
theorem raw_fp {g : Bits → Bits} (p : g∈FP) : (fun z => packed (raw g z))∈FP :=
  mem_FP_pair (mem_FP_comp (mem_FP_comp key_fp p) pairFst_mem_FP) pre_fp
theorem length (z : Bits) (b : Bool) : (token z b).length=size (key z) := by
  simp [token,size,key,pair_length]
theorem step (z : Bits) (b : Bool) : pre z++[b]=Stars.stem (token z b) := by
  simp [pre,name,token,Stars.stem,pair,List.append_assoc]

structure Prints (L : Language) (g : Bits → Bits) : Prop where
  fast : g∈FP
  linked : ∀ z, Shores.linked (g (key z))
  right : ∀ z b, Stars.vertex (g (key z)) (token z b)
  relation : ∀ z b, Stars.live (g (key z)) (token z b) ↔ token z b∈L

theorem printer {L : Language} (h : L∈NP) : ∃ g, Prints L g := by
  have p : UnaryFn size :=
    ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 4)
  obtain ⟨g,fp,f⟩ := Shores.free_family (mem_NP_preimage pairSnd_mem_FP h) p
    (fun x => by unfold size;omega) (fun x => by unfold size;omega)
  have right (z b) := ((f (key z)).2.1 _).mpr (length z b)
  refine ⟨g,fp,fun z => (f (key z)).1,right,fun z b => ?_⟩
  rw [(f _).2.2 _ (right z b),Set.mem_preimage,pairSnd_pair]

variable {L : Language} {g : Bits → Bits}
theorem read_k15 (p : Prints L g) (z : Bits) (b : Bool) :
    Static.value (Static.base (g (key z))) (token z b)=1 ↔ token z b∉L :=
  (p.linked z _ (p.right z b)).2.2.2.trans (not_congr (p.relation _ _))

theorem yes_raw (p : Prints L g) (z : Bits) (b : Bool) :
    yes (child (raw g z) b) ↔ token z b∈L := by
  rw [←p.relation]
  change PNP.PrefixLanguage.Live (pairFst (g (key z))) (pre z++[b]) ↔ _
  rw [step]
  simp only [Stars.live,Stars.edge,p.right,true_and]
  rfl

theorem source (p : Prints L g) (z : Bits) :
    ∃ φ, Ports.Source (raw g z).1 (raw g z).2 φ := by
  let a := token z false
  have s := (p.linked z a (p.right z false)).1.2.2 none
  have t : ThreeSAT.Witness (pairFst (g (key z))) (Pinned.easy++a) := s.1
  obtain ⟨φ,e,len,_⟩ := t.1
  refine ⟨φ,e,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ t.2),?_⟩
  have l : (pre z++[false]).length=(Pinned.easy++a).length := by
    rw [step];rfl
  rw [List.length_append,List.length_singleton] at l
  exact lt_of_lt_of_le (show (pre z).length<(Pinned.easy++a).length from l.le) len

def query (g : Bits → Bits) (z : Bits) := Ports.stage none (raw g z)
def role (g : Bits → Bits) (z : Bits) (a : SixPorts.Role) := Ports.stage a (raw g z)
theorem uniform (p : Prints L g) (a : SixPorts.Role) :
    (fun z => packed (role g z a))∈FP := by
  obtain ⟨f,h,e⟩ := Ports.uniform a
  exact mem_FP_of_eq (mem_FP_comp (raw_fp p.fast) h) (fun z => (e _).symm)
theorem kids (p : Prints L g) (z : Bits) (b : Bool) :
    yes (child (query g z) b) ↔ token z b∈L := by
  obtain ⟨φ,h⟩ := source p z
  exact (Ports.literal h b).trans (yes_raw p z b)
theorem trial (p : Prints L g) (z : Bits) (b : Bool) :
    yes (role g z (some b)) ↔ token z b∈L := by
  obtain ⟨φ,h⟩ := source p z
  exact (Ports.port h b).trans (yes_raw p z b)
theorem fresh (p : Prints L g) (z : Bits) :
    ¬ThreeSAT.Witness (query g z).1 (query g z).2 := by
  obtain ⟨φ,h⟩ := source p z
  exact Ports.nonterminal h
theorem forced (p : Prints L g) (z : Bits) (b : Bool) :
    Forced (query g z) b ↔ ∀ i, token z i∈L ↔ i=b :=
  ⟨fun f i => (kids p z i).symm.trans (f.2 i),
   fun h => ⟨fresh p z,fun i => (kids p z i).trans (h i)⟩⟩

theorem all (p : Prints L g) {z t : Bits} (e : z.length=t.length) (a b : SixPorts.Role) :
    Physical (role g z a) (role g t b) ∧ exposed 2 (role g z a)=exposed 2 (role g t b) := by
  have eq : key z=key t := by rw [key,key,e]
  obtain ⟨φ,h⟩ := source p z
  have source' : pairFst (g (key z))=φ.encode := h.code
  unfold role raw
  rw [←eq]
  exact Ports.same_input source' _ _ _ _
end
end KnotRoundTrip.Next.Batch
