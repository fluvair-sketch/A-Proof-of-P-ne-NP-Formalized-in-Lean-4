import VLBatch
import VLSelectorControl

/-!
One and the same globally FP-selectable control shares the full
tensor range, all four-port prices, and the order of both nonuniform
circuit resources. The public words themselves are also supplied to
both circuits. These statements do not assume a collapse.
-/
namespace VerifierLift.Range
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open VerifierLift.Tables VerifierLift.Hybrid
open DefectTensor (Axis)
open Registers (Bits)
open Sparse (Controls)
open Parity (F Aff Wire)
variable {m n q L k s : ℕ}

def feed (A : Finset (Index L)) (x : Word) : Sparse.Input A :=
  (fun a => if R x a.val.val then 1 else 0,tape L x)
def Gates (A : Finset (Index L)) (q k : ℕ) :=
  ∃ f : Wire (Sparse.Input A), Parity.Computes k f ∧
    ∀ x : Word, x.length ≤ L → (f (feed A x) ≠ 0 ↔ x ∈ high q)

theorem equals_on (A : Finset (Index L)) {x : Word} (iff' : x ∈ D ↔ x ∈ Control.easy) :
    feed A x = Control.feed A x := by
  refine Prod.ext ?_ rfl
  funext a
  by_cases h : x ∈ D
  · simp [feed,Control.feed,Control.row,R,Control.allow,h,iff'.mp h]
  · simp [feed,Control.feed,Control.row,R,Control.allow,h,mt iff'.mpr h]

theorem shared_upper (sq : L ≤ s^2) (hm : 0 < m) (budget : L ≤ m^4) (hq : 15 ≤ q) :
    ∃ A : Finset (Index L), A.card ≤ (L+1)^2 * 2^s ∧
    ∃ f : Wire (Sparse.Input A), Parity.Computes (8*m^3) f ∧
      ∀ x : Word, x.length ≤ L →
        (f (Sparse.present A x) ≠ 0 ↔ x ∈ Source.expensive q) ∧
        (f (feed A x) ≠ 0 ↔ x ∈ high q) := by
  obtain ⟨A,l,cover⟩ := Sparse.dictionary sq
  obtain ⟨f,hf,both⟩ := Control.shared cover hm budget hq
  refine ⟨A,l,f,hf,fun x len => ⟨(both x len).1,?_⟩⟩
  rw [price hq]
  by_cases h : x ∈ D
  · have eq : feed A x = Sparse.present A x := by
      refine Prod.ext ?_ rfl
      funext a
      simp [feed,Sparse.present,tab,R,h]
    rw [eq,(both x len).1,Source.threshold hq]
    exact iff_of_true (safe h) h
  · have iff' := iff_of_false h (mt (show x ∈ Control.easy → x ∈ D from fun p => contains p) h)
    rw [equals_on A iff',(both x len).2,(Control.solved hq).1,iff']

theorem products (hq : 15 ≤ q) (hm : 0 < m) (budget : 1296*m^4 ≤ L)
    {A : Finset (Index L)} (sol : Gates A q k) : m^3 ≤ k+1 := by
  obtain ⟨f,hf,ok⟩ := sol
  rw [← Registers.addr_count]
  apply Parity.cube (Control.affine_inputs A m) hf
  intro v
  have e := ok (Control.cubeWord v) ((Control.cube_length hm v).trans budget)
  have iff' : Control.cubeWord v ∈ D ↔ Control.cubeWord v ∈ Control.easy :=
    ⟨fun h => (Control.cube_easy v).mpr (Control.cube_evidence _ (safe h)),fun h => contains h⟩
  rw [equals_on A iff',price hq,iff',Control.cube_easy] at e
  exact not_iff_not.mp e

theorem probes (hq : 15 ≤ q) {A : Finset (Index L)} (sol : Gates A q k)
    (budget : n*n + 29*n + 14*k + 56 ≤ L) : 2^n ≤ A.card := by
  by_contra! small
  obtain ⟨s,h⟩ := Control.trial_hidden small
  obtain ⟨f,hf,ok⟩ := sol
  let e : Controls (k+2) → Sparse.Input A := fun v => (0,tape L (Control.trial s v))
  have he : Aff e := by
    intro u v
    apply Prod.ext
    · simp [e]
    · exact Control.trial_aff s _ L u v
  have comp : Parity.Computes k (fun x => f x + 1) := by
    obtain ⟨m,le,G,b,g⟩ := hf
    exact ⟨m,le,G,b,.plus g (.const 1)⟩
  have detect (v : Controls (k+2)) : f (e v)+1 = 0 ↔ v = 0 := by
    have hit := ok (Control.trial s v) (by rw [Control.len_trial];omega)
    have iff' : Control.trial s v ∈ D ↔ Control.trial s v ∈ Control.easy := by
      refine ⟨fun z => ?_,fun z => contains z⟩
      have valid := ((Control.witness_iff (Sparse.exact_syntax s v) (Control.hint s)
        (pick (Control.trial s v))).mp z).2
      exact (Control.trial_yes _ _).mpr (((Sparse.accepted _ _ _).mp valid).2.2)
    rw [equals_on A iff',price hq,iff',h,Control.trial_yes] at hit
    exact ((by decide : ∀ a : F, a+1=0 ↔ a≠0) (f (e v))).trans hit
  have bound := Parity.cube he comp detect
  rw [Fintype.card_fin] at bound
  omega

theorem summary (hq : 15 ≤ q) :
    high q ∈ P ∧ NPComplete (Source.expensive q) ∧
    (∀ L, family L R = family L ThreeSAT.Witness) ∧
    (∀ L q a b, Batch.Charged (Batch.panel L ThreeSAT.Witness) q a b ↔
      Batch.Charged (Batch.panel L R) q a b) ∧
    (Uniform ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ¬Uniform) :=
  ⟨by rw [price hq];exact fast,(Source.complexity hq).1,
    equal_families,fun L => (Batch.simultaneous L).2,uniform_iff,original⟩

end
end VerifierLift.Range
