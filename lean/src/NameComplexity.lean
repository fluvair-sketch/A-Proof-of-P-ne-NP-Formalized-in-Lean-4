import NameTag

/-! A variable transposition can change the complexity of the
*ordered* positive address test on a family of genuine middle boards.
The assignment spaces are still uniformly isomorphic, and the
unlabelled decision is easy in both presentations. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

def title (s : Bool) : Language := {x | Thread.best (label s x) (Guard.start (label s x))}
def fromBoard (s : Bool) (z : W) := text s z (col false z)
def recognize (s : Bool) : Language :=
  {z | Thread.best (fromBoard s z) (Guard.start (fromBoard s z))}
def optimize (s : Bool) :=
  ∃ f∈FP, ∀ x, Thread.best (label s x) (f (panel x))
def full (s : Bool) :=
  ∃ f∈FP, ∀ z, Thread.best (fromBoard s z) (f z)

theorem simple : title false=Set.univ ∧ title true=SAT.languageᶜ := by
  constructor <;> ext x <;> simp [title,highest]

theorem known : optimize false := by
  have f := mem_FP_comp (generate false) Guard.start_fp
  exact ⟨_,f,fun x => (highest false x).mpr (fun h => Bool.false_ne_true h.1)⟩

theorem necessary (h : optimize true) : P=NP := by
  obtain ⟨f,p,v⟩ := h
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  have a := mem_FP_comp panel_fp p
  have b := mem_FP_comp (label_fp true) Guard.start_fp
  apply (Board.eq_fp a b).not.of_iff
  intro x
  have e : f (panel x)=Guard.start (label true x) ↔ x∉SAT.language := by
    rw [←show (¬(true=true ∧ x∈SAT.language)) ↔ x∉SAT.language by simp,←highest]
    exact ⟨fun eq => eq ▸ v x,fun t => (Thread.max_unique _).unique (v x) t⟩
  exact (not_congr e).trans not_not

theorem sufficient (s : Bool) (e : P=NP) : full s := by
  obtain ⟨f,p,a⟩ := BarrierRoundTrip.Boundary.selector_iff.mpr e
  have u := mem_FP_comp (generate s) p
  exact ⟨_,u,fun z => (BarrierRoundTrip.Boundary.one_word _ _).mp (a _)⟩

theorem tight : (optimize true ↔ P=NP) ∧ (full true ↔ P=NP) := by
  have each (h : full true) : optimize true := by
    obtain ⟨f,p,r⟩ := h
    exact ⟨f,p,fun x => r (panel x)⟩
  exact ⟨⟨necessary,fun e => each (sufficient _ e)⟩,⟨necessary ∘ each,sufficient _⟩⟩

theorem complete : coNPComplete (recognize true) := by
  have w : fromBoard true∈FP := generate true
  have q := mem_FP_pair w (mem_FP_comp w Guard.start_fp)
  have e : recognize true = (fun z => pair (fromBoard true z) (Guard.start (fromBoard true z)))
      ⁻¹' BarrierRoundTrip.Boundary.peak := by
    ext z
    simp only [recognize,Set.mem_ofPred_eq,Set.mem_preimage,BarrierRoundTrip.Boundary.peak,
      pairFst_pair,pairSnd_pair]
  have a : recognize true∈coNP := by
    rw [e]
    exact mem_complClass.mpr (mem_NP_preimage q
      (mem_complClass.mp BarrierRoundTrip.Boundary.co_complete.1))
  have hard : coNPHard (SAT.languageᶜ) := SAT.NPHard_language.compl
  refine ⟨a,hard.of_reduction ⟨panel,panel_fp,fun x => ?_⟩⟩
  change x∈SAT.languageᶜ ↔ x∈title true
  rw [simple.2]

/-- Hardness of a non-invariant demand does not imply that the two
feeds of a shared program must conflict on the answer to the P task. -/
theorem distinction : (∀ s, fromBoard s∈FP) ∧
    (∀ s z, fromBoard s z∈ThreeSAT.language ↔ asks z) ∧
    (∀ z, (fromBoard false z).length=(fromBoard true z).length) ∧
    (∀ x, rawQuestion (originalBoard false) (jobsFor x) ∧
      rawQuestion (originalBoard true) (jobsFor x) ∧
      Guard.start (label false x)=Guard.start (label true x) ∧
      ∀ s, ThreeSAT.Witness (label s x) []) ∧
    optimize false ∧ coNPComplete (recognize true) ∧
    (optimize true ↔ P=NP) := by
  refine ⟨generate,fun s z => unchanged _ _ _,fun _ => equal_size _ _,?_,known,complete,tight.1⟩
  intro x
  have y (b : Bool) : rawQuestion (originalBoard b) (jobsFor x) := by
    rw [witness_side,image];exact panel_yes x
  exact ⟨y _,y _,(common x).2.1, (common x).2.2.1⟩

end
end KnotRoundTrip.Next.NameSwap
