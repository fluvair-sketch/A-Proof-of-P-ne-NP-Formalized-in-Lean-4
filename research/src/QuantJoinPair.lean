import QuantPair
import QuantCombine

/-! Two individually false responses to the whole packet, one
successful assembled native code. The combined code is explicitly
printed, with the field and the deadline unchanged. -/
namespace CoastlineQ.Quant.PairDemo
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits)
open scoped Classical
noncomputable section

def both := BoolFormula.conj (G false) (G true)
def code := (Print.stageFormula 83 both .tru).compileRaw (Native.width 83)
def assigned := Groups.labels (Native.width 83) both
def activation (b : Bool) : NativeJoin.Stage (P b).D.toTM.Q := fun _ _ => true

private theorem mergeGeneral (z : Finset Bits) (p q : BoolFormula) :
    z.filter (fun x => (BoolFormula.conj p q).eval (Table.atBit x)=true)=
      z.filter (fun x => p.eval (Table.atBit x)=true) ∩
        z.filter (fun x => q.eval (Table.atBit x)=true) := by
  ext x
  simp only [Finset.mem_filter,BoolFormula.eval,Bool.and_eq_true,Finset.mem_inter]
  tauto

theorem merge (b : Bool) : assigned=S b false ∩ S b true :=
  mergeGeneral (Native.words (Native.width 83)) (G false) (G true)

private theorem combineGeneral {Q : Packet} {on : NativeJoin.Stage Q.D.toTM.Q}
    {u v : Finset Bits} (a : Groups.inductionRows Q on u) (z : Groups.inductionRows Q on v) :
    Groups.inductionRows Q on (u∩v) := by
  intro r l
  by_contra no
  obtain ⟨x,miss,force⟩ := Staged.grows Q id on r l _ no
  exact miss (Finset.mem_inter.mpr ⟨force u Finset.inter_subset_left (a r l),
    force v Finset.inter_subset_right (z r l)⟩)

theorem vars_ok (k : Bool) : Groups.legal (Native.width 83) (G k) := by
  intro j h
  cases k <;> simp [G,BoolFormula.vars] at h <;> unfold Native.width <;> omega

theorem inductionBoth (b : Bool) :
    Groups.inductionRows (P b) (activation b) assigned := by
  rw [merge b]
  exact combineGeneral (first b) (second b)

theorem assembled (b : Bool) (rel : Origin.reliable (P b).D.toTM Neighbor.inputTask) :
    ∀ r∈rows (P b), Staged.passes (P b) id (activation b) r assigned := by
  obtain ⟨T,truth⟩ := QuantOrigin.optimal (P b).D.toTM Neighbor.inputTask
  intro r len
  by_contra fail
  obtain ⟨j,m,a,v,dec,old,miss⟩ :=
    Staged.locate (timing b) rel truth.toExact (inductionBoth b r len) fail
  have block (i) (k : i∈Groups.jobs (P b).D.toTM Neighbor.inputTask) :
      ¬Groups.risk (P b) (activation b) i j m a v := by
    obtain ⟨flag,guard⟩ := per b i k
    have small : assigned ⊆ S b flag := by
      rw [merge b]
      cases flag
      · exact Finset.inter_subset_left
      · exact Finset.inter_subset_right
    exact guard.2 r len _ _ _ _ dec (Staged.larger_live small old)
  rcases miss with lost|⟨touch,wrote,absent⟩
  · exact block none (Groups.contains _ _) lost
  · let k := Staged.key (P b) m v
    have ne : k ∉ QuantOrigin.keys (P b).D.toTM Neighbor.inputTask :=
      mt (QuantOrigin.hit_iff truth.toExact k).mpr absent
    exact block (some k) ((Groups.member _).mpr ⟨old.2.1,ne⟩) ⟨rfl,touch,wrote⟩

theorem output (b : Bool) :
    code.WellFormed (Native.width 83) ∧ code.encode.length≤35903 ∧
    Native.invariantOfCode (k:=2) (P b).D (P b).w code =
      Staged.protectedAt (P b) id (activation b) assigned := by
  have good : Groups.legal (Native.width 83) both := by
    intro j hj
    simp only [both,BoolFormula.vars,Finset.mem_union] at hj
    exact hj.elim (vars_ok false j) (vars_ok true j)
  have base := Groups.print (P:=P b) (F:=both) good (Print.stageFits_always (desc b) 83)
  obtain ⟨u,c,h⟩ := base
  refine ⟨u,c.trans ?_,h⟩
  change (Table.price 587 29)≤35903
  decide

theorem check (b : Bool) (r : Bits) :
    Native.clears (P b).D (P b).w (P b).d (P b).cfg (P b).state code r ↔
      Staged.passes (P b) id (activation b) r assigned := by
  rw [Native.clears,(output b).2.2];rfl

theorem passes_all :
    Native.within (P false).w 40 code ∧
    ∀ r∈rows (P false), Native.clears (P false).D (P false).w (P false).d
      (P false).cfg (P false).state code r := by
  exact ⟨⟨(output false).1,(output false).2.1.trans (by decide)⟩,
    fun r l => (check false r).mpr (assembled false goodMachine r l)⟩

theorem query (b : Bool) :
    reader (P b) id assigned=NativeJoin.meet (upstream b false) (upstream b true) := by
  rw [←reader_eq,←reader_eq,merge b]
  funext t m a v
  apply Bool.eq_iff_iff.mpr
  rw [NativeJoin.meet,Bool.and_eq_true,read,read,read,Finset.mem_inter]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
theorem retest :
    ¬Native.clears (P true).D (P true).w (P true).d (P true).cfg (P true).state code
      (record 1 3) := by
  rw [check,Staged.passes,Staged.protectedAt,query]
  decide +kernel

theorem nontrivial :
    (∀ flag : Bool, ¬∀ r∈rows (P false),
        Staged.passes (P false) id (activation false) r (S false flag)) ∧
    code.encode.length≤40^3 ∧
    ∀ b : Bool, (∀ r∈rows (P b),
      Native.clears (P b).D (P b).w (P b).d (P b).cfg (P b).state code r) ↔
      Origin.reliable (P b).D.toTM Neighbor.inputTask := by
  refine ⟨neither false,passes_all.1.2,fun b => ?_⟩
  constructor
  · intro h;cases b
    · exact goodMachine
    · exact (retest (h _ (length true 1 3))).elim
  · exact fun rel r l => (check _ _).mpr (assembled _ rel r l)

end
end CoastlineQ.Quant.PairDemo
#print axioms CoastlineQ.Quant.PairDemo.assembled
#print axioms CoastlineQ.Quant.PairDemo.passes_all
#print axioms CoastlineQ.Quant.PairDemo.nontrivial
