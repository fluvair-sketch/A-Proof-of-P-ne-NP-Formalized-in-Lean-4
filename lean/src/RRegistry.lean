import HChallenge
import CTop

/-! A fixed reduction from the original prefix relation to exact 3-SAT.
Any public, sound ordinary gate determines a Good table. A witnessed
switch thus detects the *same* live address actually refused by the
original gate. The decision to test this address uses no witness. -/
namespace KnotRoundTrip.Next.Register
open Complexity Complexity.SAT BarrierRoundTrip PNP
open PNP.TriangleSimulation (Probe)
open Thread (Public Built ports allowed)
open Plain (sound price discarded)
open Edge (W Y Good)
open scoped Classical
noncomputable section
abbrev Gate := W → W → Bool
structure Reduction where
  apply : W → W
  fp : apply∈FP
  sat : ∀ z, z∈PrefixLanguage.language ↔ apply z∈ThreeSAT.language

theorem exists_reduction : Nonempty Reduction := by
  obtain ⟨f,fast,ok⟩ := ThreeSAT.NPHard_language _ PrefixLanguage.mem_NP
  exact ⟨⟨f,fast,ok⟩⟩

def fixed := Classical.choice exists_reduction
def origin (z : W) := Shores.repeated z false
def agrees (r : Reduction) (d : Gate) (c : Probe) :=
  ∀ x a : W, Y c x a ↔ ThreeSAT.Witness x a ∨
    d (r.apply (pair x a)) (origin (r.apply (pair x a)))=false

def observed (r : Reduction) (d : Gate) : Language :=
  {z | z∈pairLang ThreeSAT.Witness ∨ d (r.apply z) (origin (r.apply z))=false}

theorem screen (r : Reduction) {d : Gate} (fast : Public d) : observed r d∈P := by
  have test : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  have at0 := fast.comp (mem_FP_pair r.fp (mem_FP_comp r.fp (Shores.repeated_fp false)))
  apply FPPred.mem_P
  exact (test.or at0.not).of_iff (by
    intro z
    simp [observed,origin,Function.comp_apply])

variable {d : Gate} {g : W → W} {c : Probe} {r : Reduction}

theorem safe (built : ∀ x, Built x (g x)) (ok : ∀ x, sound x (g x) (d x))
    {z : W} (permit : d z (origin z)=false) : z∈ThreeSAT.language :=
  (Plain.zero_live (built z)).mp (ok z _ (allowed.mpr List.length_replicate) permit)

theorem good (built : ∀ x, Built x (g x)) (ok : ∀ x, sound x (g x) (d x))
    (clock : 0<c.degree) (a : agrees r d c) : Good c := by
  refine ⟨clock,fun x u h => ?_,fun x u h => (a _ _).mpr (.inl h)⟩
  rcases (a _ _).mp h with w|p
  · exact ⟨u,w,List.prefix_rfl⟩
  exact (mem_pairLang_pair _ _ _).mp ((r.sat _).mpr (safe built ok p))

theorem compiler (r : Reduction) (built : ∀ x, Built x (g x)) (fast : Public d)
    (ok : ∀ x, sound x (g x) (d x)) : ∃ c : Probe, Good c ∧ agrees r d c := by
  obtain ⟨c,p,t⟩ := Edge.compile (screen r fast)
  have a : agrees r d c := by
    intro x v
    rw [t];simp [observed]
  exact ⟨c,good built ok p a,a⟩

def Paid (z y : W) (D : W → Bool) :=
  z∈ThreeSAT.language ∧ origin z∈discarded z y D ∧
    Turn.first D (origin z)=1 ∧ Turn.second y D (origin z)= -1 ∧
    3≤price z y D ∧ Top.signed z y D=0 ∧ 2≤Top.loop z y D ∧
    ∃ a, Shores.hole y a ∧ a≠origin z ∧ Shores.side a=true ∧
      Turn.first D a=1 ∧ Turn.second y D a=0

theorem payment {z y : W} {D : W → Bool} (b : Built z y) (s : sound z y D)
    (sat : z∈ThreeSAT.language) (blocked : D (origin z)=true) : Paid z y D := by
  have live : Stars.live y (origin z) := (Plain.zero_live b).mpr sat
  have miss : origin z∈discarded z y D :=
    Finset.mem_filter.mpr ⟨allowed.mpr List.length_replicate,blocked,live⟩
  have p := Finset.card_pos.mpr (show (discarded z y D).Nonempty from ⟨_,miss⟩)
  obtain ⟨a,h,_⟩ := Thread.unique b
  obtain ⟨q,k,_⟩ := Top.pair b s
  have accept := Plain.says_no b h D s
  have sep : a≠origin z := by intro e;exact h.2 (e.symm ▸ live)
  have side := (Thread.answer ((Thread.missing b a).mp h)).1.mpr sat
  have weight : Thread.marked y (origin z)=false := decide_eq_false (fun t => t.2 live)
  have tag : Thread.marked y a=true := decide_eq_true h
  refine ⟨sat,miss,?_,?_,?_,q,?_,a,h,sep,side,?_,?_⟩
  · rw [Turn.first,blocked];rfl
  · rw [Turn.second,Turn.first,blocked,weight];rfl
  · rw [Plain.amount b];omega
  · rw [k];omega
  · rw [Turn.first,accept];rfl
  rw [Turn.second,Turn.first,accept,tag];rfl

theorem same_source (built : ∀ x, Built x (g x)) (ok : ∀ x, sound x (g x) (d x))
    (v : Good c) (a : agrees r d c) {x u : W} {b : Bool} (e : Edge.change c x u b) :
    let z := r.apply (pair x u)
    Paid z (g z) (d z) := by
  obtain ⟨n,t⟩ := (Edge.changed _ _ _ _).mp e
  have yes := VerifierLift.Local.parent (u:=(x,u)) b (v.upper _ _ t)
  have sat := (r.sat _).mp ((mem_pairLang_pair _ _ _).mpr yes)
  have z : d (r.apply (pair x u)) (origin (r.apply (pair x u)))≠false :=
    fun f => n ((a _ _).mpr (.inr f))
  exact payment (built _) (ok _) sat (Bool.eq_true_of_not_eq_false z)

end
end KnotRoundTrip.Next.Register
