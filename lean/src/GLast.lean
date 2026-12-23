import GPhysical
import JTable

/-! One and the same five-component object on both sides.
The unadjusted gate can simultaneously be exact on the second leg.
Demanding nontriviality for every fixed global public gate still has
the full strength of P≠NP. The formula itself always accepts []. -/
namespace KnotRoundTrip.Next.TwistWord
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built Public)
open Plain (sound price)
open Weave.OddCube (Corner)
open Stars (W)
open scoped Classical
noncomputable section

variable {g : W → W}

def evidence (g : W → W) (d : Register.Gate) (z : W) :=
  let x := Guard.word z
  ThreeSAT.Witness x [] ∧ Guard.start x∈Plain.discarded x (g x) (d x) ∧
  5≤price x (g x) (adjusted d x) ∧ index x d<0 ∧
  (∀ i : Corner, Brunnian.magnus 4 (whole x (g x) d i)<0 ∧
      gain x (g x) d i≠0 ∧
      Brunnian.groupWord (whole x (g x) d i)≠1) ∧
  (∀ k : ℕ, Cube.Low (Shores.span x) k (Cube.indicator ℚ (adjusted d x)) ↔ Shores.span x≤k)

def Demand (g : W → W) :=
  ∀ d : Register.Gate, Public d → (∀ x, sound x (g x) (d x)) →
    ∀ B, ∃ z∈SAT.language, B≤z.length ∧ evidence g d z

theorem sufficient (b : ∀ x, Built x (g x)) {d : Register.Gate}
    (ok : ∀ x, sound x (g x) (d x)) {z : W} (yes : z∈SAT.language)
    (refuse : d (Guard.word z) (Guard.start (Guard.word z))=true) :
    evidence g d z := by
  let x := Guard.word z
  have t : Plain.sound x (g x) (Guard.extra d x) :=
    fun a q e => ok x _ q (Bool.or_eq_false_iff.mp e).1
  have extra : Guard.extra d x (Guard.start x)=true := Bool.or_eq_true_iff.mpr (.inl refuse)
  have bad : index x d<0 := (Guard.small (b x) t yes extra).1
  have l := paid (b x) (ok x)
  have v := (Guard.small (b x) (ok x) yes refuse).2.2.1
  have ne : Sign.total x (Guard.extra d x)≠0 := bad.ne
  have high : 5≤price x (g x) (adjusted d x) := by omega
  refine ⟨Guard.empty _,v,high,bad,fun i => ?_,Sign.highest _ _ ne⟩
  exact ⟨(entry (b x) _ _).trans_lt bad,
    mt (collapse (b x) d i).1.mp bad.ne,mt (collapse (b x) d i).2.mp bad.ne⟩

theorem forced (b : ∀ x, Built x (g x)) (sep : P≠NP) :
    Demand g := by
  intro d fp ok B
  obtain ⟨z,yes,l,t⟩ := Guard.miss (Jones.Laurent.Batch.one fp ok) b sep B
  exact ⟨z,yes,l,sufficient b ok yes (t 0 Nat.one_pos)⟩

def clean (g : W → W) (d : Register.Gate) :=
  ∀ z, let x := Guard.word z
       price x (g x) (adjusted d x)=3 ∧
       ∀ i, Brunnian.groupWord (whole x (g x) d i)=1 ∧
         gain x (g x) d i=0 ∧ Sign.Drops x (Guard.extra d x)

theorem of_match {x : W} {d : Register.Gate} (b : Built x (g x))
    (m : Plain.matching x (g x) (d x)) (sat : x∈ThreeSAT.language) :
    price x (g x) (adjusted d x)=3 ∧
    ∀ i, Brunnian.groupWord (whole x (g x) d i)=1 ∧
      gain x (g x) d i=0 ∧ Sign.Drops x (Guard.extra d x) := by
  have q := (Guard.correct b m sat).2
  have u := (Sign.drop _ _).mp q
  have old := ((Plain.tight b _).mpr m).1
  have t := paid b old
  change index x d=0 at u
  exact ⟨by omega,fun i => ⟨(collapse b d i).2.mpr u,(collapse b d i).1.mpr u,q⟩⟩

theorem under_equality (fp : g∈FP) (b : ∀ x, Built x (g x)) (eq : P=NP) :
    ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧
      (∀ x, Register.exactSecond x (g x) (d x)) ∧ clean g d := by
  obtain ⟨d,p,m⟩ := (Register.criterion fp b).mpr eq
  have t x := (Register.characterization _ _ _).mp (m x)
  exact ⟨d,p,fun x => ((Plain.tight (b x) _).mpr (t x)).1,m,fun z =>
    of_match (b _) (t _) ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],Guard.empty z⟩)⟩

def nontrivial (g : W → W) (i : Corner) :=
  ∀ d, Public d → (∀ x, sound x (g x) (d x)) →
    ∃ z, gain (Guard.word z) (g (Guard.word z)) d i≠0

theorem question (fp : g∈FP) (b : ∀ x, Built x (g x)) (i : Corner) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ nontrivial g i) ∧
    (P≠NP ↔ nontrivial g i) ∧ (P≠NP ↔ Demand g) ∧
    (P=NP ↔ ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ clean g d) := by
  have need : Demand g → nontrivial g i := by
    intro h d p t
    obtain ⟨z,_,_,e⟩ := h d p t 0
    exact ⟨z,(e.2.2.2.2.1 i).2.1⟩
  have pass : P=NP → ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧ clean g d := by
    intro eq
    obtain ⟨d,p,t,_,q⟩ := under_equality fp b eq
    exact ⟨d,p,t,q⟩
  have disjoint (h : nontrivial g i) (d : Register.Gate) (p : Public d)
      (s : ∀ x, sound x (g x) (d x)) (t : clean g d) : False := by
    obtain ⟨z,ne⟩ := h d p s
    exact ne (((t z).2 i).2.1)
  have iff' : P≠NP ↔ nontrivial g i := by
    refine ⟨fun sep => need (forced b sep),fun h eq => ?_⟩
    obtain ⟨d,p,t,q⟩ := pass eq
    exact disjoint h d p t q
  refine ⟨Positive.Lap.r1_strength.trans iff',iff',⟨forced b,fun h => iff'.mpr (need h)⟩,
    ⟨pass,?_⟩⟩
  rintro ⟨d,p,t,q⟩
  exact Classical.byContradiction fun ne => disjoint (iff'.mp ne) d p t q

theorem finite (b : ∀ x, Built x (g x)) (S : Finset W) :
    ∃ d, Public d ∧ (∀ x, sound x (g x) (d x)) ∧
    ∀ z∈S, ∀ i, gain (Guard.word z) (g (Guard.word z)) d i=0 ∧
      Brunnian.groupWord (whole (Guard.word z) (g (Guard.word z)) d i)=1 := by
  refine ⟨_,Jones.Laurent.Table.publicLookup _,Jones.Laurent.Table.safety (S.image Guard.word) g,?_⟩
  intro z m i
  have h := Jones.Laurent.Table.matching b (Finset.mem_image_of_mem Guard.word m)
  have t := (of_match (b _) h
    ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],Guard.empty z⟩)).2 i
  exact ⟨t.2.1,t.1⟩

end
end KnotRoundTrip.Next.TwistWord
