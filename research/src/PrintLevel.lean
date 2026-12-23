import PrintInfinite
import ListPayload
import OracleClasses

/-! Exact characterization of the fixed relative question:
does the support contain a word of the specified length?
A printable cover suffices for one common procedure even though
the support itself need not be computable. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open OracleControl (det nondet)
open Tally (column column_fp)
open BatchRead (page values column0)
open Complexity.SAT (Assignment)
variable {R S : Language} {q : W → ℕ} {f : W → W}

theorem positive (S : Language) : target S∈nondet (oracle S) := by
  let V : Language := {w | oracle S w=true}
  obtain ⟨d,t⟩ := (PolyBound.id.add (PolyBound.const 5)).bigO
  have v : V∈det (oracle S) :=
    ⟨0,d,BarrierRoundTrip.OracleWitness.machine [],_,t,
      BarrierRoundTrip.OracleWitness.decides [] (oracle S)⟩
  refine ⟨V,v,_,pairSnd_mem_FP,Polynomial.X,Polynomial.X,fun x => ?_⟩
  simp only [target,containsLength,V,Set.mem_ofPred_eq,oracle,decide_eq_true_iff,
    Polynomial.eval_X,pairSnd_pair]
  exact exists_congr fun w => ⟨fun a => ⟨a.2.ge,a.2.le,a.1⟩,
    fun a => ⟨a.2.2,le_antisymm a.2.1 a.1⟩⟩

def padded (q : W → ℕ) (x : W) := pair x (rule (q x))
def atLength (f : W → W) (u : W) := f (pair (rule (pairFst u).length) (pairSnd u))
def count (q : W → ℕ) (x : W) := q (rule x.length)
def hit (f : W → W) (z : W) (i : ℕ) :=
  let x := pairFst (column 0 z)
  (atLength f (pair x (rule i))).length=x.length ∧
    Assignment.get (column 1 z) i=true
def accept (f : W → W) : Language := {z | ∃ i < (column 0 z).length, hit f z i}

theorem padded_fp (g : UnaryFn q) : padded q∈FP := mem_FP_pair id_mem_FP g.mem_FP
theorem index_fp (p : f∈FP) : atLength f∈FP :=
  mem_FP_comp (mem_FP_pair (UnaryFn.length pairFst_mem_FP).mem_FP pairSnd_mem_FP) p
theorem count_fp (g : UnaryFn q) : UnaryFn (count q) :=
  g.comp (UnaryFn.length id_mem_FP).mem_FP

theorem accept_P (p : f∈FP) : accept f∈P := by
  have t := mem_FP_comp (column_fp 0) pairFst_mem_FP
  have b := mem_FP_comp pairFst_mem_FP t
  have v := mem_FP_comp (mem_FP_pair b UnaryFn.index.mem_FP) (index_fp p)
  have r := (FPPred.eq (UnaryFn.length v) (UnaryFn.length b)).and
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP (column_fp 1)) UnaryFn.index)
  refine FPPred.mem_P ((FPPred.exists_lt (UnaryFn.length (column_fp 0)) r).of_iff
    (q:=fun z => z∈accept f) ?_)
  intro x
  simp only [accept,hit,Set.mem_ofPred_eq,Function.comp_apply,rule,pairFst_pair,pairSnd_pair,
    List.length_replicate,Assignment.get]

def answers (S : Language) (q : W → ℕ) (f : W → W) (x : W) :=
  values (oracle S) (padded (count q)) (atLength f) x

theorem valid_read (S : Language) (q : W → ℕ) (f : W → W) (x : W)
    (i : ℕ) (t : i<(padded (count q) x).length) :
    hit f (answers S q f x) i ↔
      (f (pair (rule x.length) (rule i))).length=x.length ∧
      f (pair (rule x.length) (rule i))∈S := by
  have r := (BatchRead.both (oracle S) (padded (count q)) (atLength f) x t).2
  rw [hit,answers]
  simp only [column0,r]
  simp only [atLength,padded,pairFst_pair,pairSnd_pair,oracle,decide_eq_true_iff]

theorem search (c : covers R q f) (a : S⊆R) (x : W) :
    answers S q f x∈accept f ↔ x∈target S := by
  have h : (column 0 (answers S q f x)).length=(padded (count q) x).length :=
    congrArg List.length (column0 _ _ _ _)
  constructor
  · rintro ⟨i,l,v⟩
    obtain ⟨t,u⟩ := (valid_read _ _ _ _ _ (l.trans_eq h)).mp v
    exact ⟨_,u,t⟩
  rintro ⟨y,t,e⟩
  obtain ⟨i,v,b⟩ := c y (a t)
  change y.length=x.length at e
  rw [e] at v b
  have l : i<(padded (count q) x).length := by
    rw [padded,pair_length,rule,List.length_replicate,count];omega
  exact ⟨i,l.trans_eq h.symm,(valid_read _ _ _ _ _ l).mpr (by rw [b];exact ⟨e,t⟩)⟩

theorem cheap (p : listed R) (a : S⊆R) : target S∈det (oracle S) := by
  obtain ⟨q,m,f,h,c⟩ := p
  have t := BatchRead.ready (oracle S) (padded_fp (count_fp m)) (index_fp h) (accept_P h)
  have e : {x | answers S q f x∈accept f}=target S := Set.ext (search c a)
  rw [←e];exact t

theorem characterization (R : Language) :
    listed R ↔ ∀ S⊆R, S.Infinite → target S∈det (oracle S) := by
  refine ⟨fun h _ a _ => cheap h a,?_⟩
  intro h;by_contra p
  obtain ⟨H,s,t,_,g⟩ := produce p
  exact (g H t ⟨0,fun _ m _ => m⟩).2 (h H s t)

end
end KnotRoundTrip.Next.Printability
