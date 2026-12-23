import GMax
import WDegree
import WBound
import JFamily

/-! The tested address is positive, is itself a candidate, and its
complete certificate is printed independently of the old SAT answer.
The same positive input works against every member of a polynomial
menu. The multiplication signs below are in the address cube. -/
namespace KnotRoundTrip.Next.Guard
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built Public ports allowed marks)
open Stars (W)
open Shores (SAT3)
open scoped Classical
noncomputable section
variable {g : W → W}

def covered (p : Jones.Laurent.Batch.Family g) (z : W) :=
  ∃ i<p.width (word z), p.test (word z) i (start (word z))=false

theorem fast (p : Jones.Laurent.Batch.Family g) : FPPred (covered p) := by
  have x := mem_FP_comp pairFst_mem_FP word_fp
  have h := p.uniform.comp (mem_FP_pair (mem_FP_pair x pairSnd_mem_FP) (mem_FP_comp x start_fp))
  apply (FPPred.exists_lt (p.bounded.comp word_fp) h.not).of_iff
  intro z
  simp [covered]

theorem true_yes (p : Jones.Laurent.Batch.Family g) (b : ∀ x, Built x (g x))
    {z : W} (h : covered p z) : z∈SAT.language := by
  obtain ⟨i,l,t⟩ := h
  by_contra no
  have q := (actual b z).mpr no
  exact q.2 (p.safe _ i l _ (allowed.mpr (preset z).1.1) t)

theorem miss (p : Jones.Laurent.Batch.Family g) (b : ∀ x, Built x (g x))
    (sep : P≠NP) (B : ℕ) :
    ∃ z∈SAT.language, B≤z.length ∧
      ∀ i<p.width (word z), p.test (word z) i (start (word z))=true := by
  have valid : FPPred (fun z => z∈ThreeSAT.Syntax.language) :=
    exists_decisionFn_of_mem_P ThreeSAT.Syntax.language_mem_P
  have ok : ∀ z, z∈ThreeSAT.Syntax.language ∧ covered p z → z∈ThreeSAT.language := by
    intro z h
    rw [ThreeSAT.language_eq_cnfsat_inter_syntax]
    exact ⟨true_yes p b h.2,h.1⟩
  obtain ⟨w,y,no⟩ := Edge.missing 1 B sep _ (valid.and (fast p)) ok
  let z := Edge.instanceOf 1 B w
  have u : z∈ThreeSAT.language := (Edge.reduction 1 B w).mp y
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at u
  exact ⟨z,u.1,(Edge.short 1 B y).1,fun i k =>
    Bool.eq_true_of_not_eq_false fun h => no ⟨u.2,i,k,h⟩⟩

theorem small {z : W} {D : W → Bool} (b : Built (word z) (g (word z)))
    (ok : Plain.sound (word z) (g (word z)) D)
    (yes : z∈SAT.language) (refused : D (start (word z))=true) :
    let x := word z
    Sign.total x D<0 ∧ ¬ Sign.Drops x D ∧
    start x∈Plain.discarded x (g x) D ∧
    start x∈Plain.discarded x (g x) (Sign.cut x D) ∧
    3≤Plain.price x (g x) (Sign.cut x D) := by
  let x := word z
  have sat := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,empty z⟩
  have h := preset z
  have addr : start x∈ports x := allowed.mpr h.1.1
  have m : start x∈marks x (Sign.cut x D) :=
    Finset.mem_filter.mpr ⟨addr,Bool.and_eq_true_iff.mpr ⟨refused,decide_eq_true h.2.1⟩⟩
  have no : ¬Thread.best x (start x) := fun v => (top z).mp v yes
  have live := (b.2.2 _ ((b.2.1 _).mpr h.1.1)).mpr no
  have l := Sign.vs b ok sat
  have ne : Sign.total x D≠0 := fun w => no (l.2 w _ m (distinct x))
  have r : start x∈Plain.discarded x (g x) (Sign.cut x D) :=
    Finset.mem_filter.mpr ⟨addr,(Finset.mem_filter.mp m).2,live⟩
  refine ⟨lt_of_le_of_ne l.1 ne,mt (Sign.drop _ _).mp ne,Finset.mem_filter.mpr
    ⟨addr,refused,live⟩,r,?_⟩
  have pos := Finset.card_pos.mpr (show (Plain.discarded x (g x) (Sign.cut x D)).Nonempty from ⟨_,r⟩)
  rw [Plain.amount b]
  change 3≤1+2*(Plain.discarded x (g x) (Sign.cut x D)).card
  omega

theorem five {z : W} {D : W → Bool} (b : Built (word z) (g (word z)))
    (ok : Plain.sound (word z) (g (word z)) D)
    (yes : z∈SAT.language) (refused : D (start (word z))=true)
    (root : D (Register.origin (word z))=true) :
    5≤Plain.price (word z) (g (word z)) D := by
  let x := word z
  let a := start x
  let o := Register.origin x
  have sat := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,empty z⟩
  have first : a∈Plain.discarded x (g x) D := (small b ok yes refused).2.2.1
  have second : o∈Plain.discarded x (g x) D :=
    Finset.mem_filter.mpr ⟨allowed.mpr List.length_replicate,root,(Plain.zero_live b).mpr sat⟩
  have sub : ({a,o} : Finset W)⊆Plain.discarded x (g x) D := by
    intro w h
    rw [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact first
    exact second
  have count := Finset.card_le_card sub
  rw [Finset.card_pair (distinct x)] at count
  rw [Plain.amount b]
  change 5≤1+2*(Plain.discarded x (g x) D).card
  omega
end
end KnotRoundTrip.Next.Guard
