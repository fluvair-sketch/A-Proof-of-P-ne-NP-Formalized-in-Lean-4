import TwinControl
import TwinDouble

/-! Exact endpoint of the two-arm argument. This is a theorem about
the remaining obligation. Neither direction asserts it unconditionally. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built)
open Register (Gate)
open Stars (W)
open JointLink (x0 y0)
open JointLink.Artin (lock)
open scoped Classical
noncomputable section

def persistent (g : W → W) :=
  ∀ D, Public D → Center.safe g paths D →
  ∀ B, ∃ z∈SAT.language, B≤z.length ∧ 2≤factorCount D (Guard.word z)

def paired_signal (D : Gate) (m : W) :=
  let d := cleanTable D
  ∀ j, leftWord x0 (lock x0 y0 j) d m≠1 ∧
    corrected x0 (lock x0 y0 j) d m≠1 ∧
    (polynomial d m j).eval (-4)=4*(leftValue d m j).eval (-4)

variable {g : W → W} {D : Gate} {m : W}
theorem one_problem (b : ∀ x, Built x (g x)) (s : Center.safe g paths D) (v : known m) :
    (2≤factorCount D m ↔ 3≤Center.observed g (cleanTable D) m (text m false)) ∧
    (2≤factorCount D m ↔ 5≤price g (cleanTable D) m) ∧
    (2≤factorCount D m ↔ 7≤price g (cleanTable D) m) ∧
    (2≤factorCount D m ↔ paired_signal D m) := by
  have eq := twice b s v
  have yes := (middle_sat m).mp ((ThreeSAT.mem_language_iff_witness _).mpr ⟨[],v⟩)
  have ss := sound_clean b s
  have right : 2≤factorCount D m ↔ 5≤price g (cleanTable D) m := by omega
  refine ⟨by omega,right,by omega,right.trans ?_⟩
  constructor
  · intro big j
    obtain ⟨f,t⟩ := paired_value b s v j
    have high := (sees b ss yes j).1.mpr big
    exact ⟨mt t.mpr high,high,f⟩
  intro seen
  exact (sees b ss yes 0).1.mp (seen 0).2.1

theorem stage (b : ∀ x, Built x (g x)) :
    persistent g ↔ P≠NP := by
  constructor
  · intro all
    apply (demand_iff b 7 (by decide) (by decide)).mp
    intro d p s B
    obtain ⟨z,y,l,t⟩ := all d p s B
    have a := (one_problem b s (applies z)).2.2.1.mp t
    exact ⟨z,y,l,a.trans (cheaper b s _ true).2⟩
  intro h D p s B
  obtain ⟨z,y,l,t⟩ := (demand_iff b 7 (by decide) (by decide)).mpr h
    (cleanTable D) (public_clean p) (sound_clean b s) B
  exact ⟨z,y,l,(one_problem b s (applies z)).2.2.1.mpr t⟩

/-- All three properties are produced simultaneously by the same rule
under collapse. One must not use the unadjusted right word on one side
of the contradiction and the corrected one on the other side. -/
theorem collapse (b : ∀ x, Built x (g x)) (e : P=NP) :
    ∃ D, Public D ∧ Center.safe g paths D ∧ ∀ z,
      let m := Guard.word z
      let d := cleanTable D
      factorCount D m=1 ∧ Center.observed g d m (text m false)=1 ∧
      price g d m=3 ∧
      (∀ (G : Type) [Group G] (X F : G), leftWord X F d m=1 ∧ corrected X F d m=1) ∧
      (∀ j, Reverse.backward x0 (lock x0 y0 j) (Center.atCenter d m) (text m true)≠1) := by
  let D := Center.issued paths
  have s := Center.honest b paths
  refine ⟨D,Center.uniform (P_subset_NP path_fp) e,s,fun z => ?_⟩
  let m := Guard.word z
  let d := cleanTable D
  have v : known m := applies z
  have a := (cheaper b s m true).2.trans_eq (optimal b (always z)).2.2
  have ss : Center.safe g paths d := sound_clean b s
  have h := (necessary b ss (always z)).2
  have eq : price g d m=3 := le_antisymm a h
  have t := twice b s v
  have right : price g d m+1=4*factorCount D m := t.2.2.1
  have left : Center.observed g d m (text m false)+1=2*factorCount D m := t.2.1
  have count' : factorCount D m=1 := by omega
  have L : Center.observed g d m (text m false)=1 := by omega
  have gap : excess d m=0 := by
    change excess (cleanTable D) m=0
    rw [t.2.2.2.2.2,count']
  have zero : leftCount d m=0 := by
    have hit : excess d m=2*leftCount d m := doubles b s v
    omega
  have q (i) : Plain.sound (text m i) (g (text m i))
      (Center.atCenter d m (text m i)) := ss _ _ (arm m i)
  refine ⟨count',L,eq,fun G inst X F => ?_,fun j =>
    (Reverse.detect (b _) (q true) j).1.mpr ((Reverse.amounts (b _) (q true)).2.2.1.mp eq.ge)⟩
  constructor
  · unfold leftWord
    rw [Reverse.factor (b _) (q false)]
    unfold leftCount at zero
    rw [zero,pow_zero,JointLink.Artin.tie];group
  rw [reduced b ss (show m∈SAT.language from always z),gap,pow_zero,JointLink.Artin.tie]
  group

theorem final_status (b : ∀ x, Built x (g x)) :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ persistent g) ∧
    (persistent g ↔ P≠NP) ∧ demand g 3 :=
  ⟨Positive.Lap.r1_strength.trans (stage b).symm,stage b,unavoidable_three b⟩
end
end KnotRoundTrip.Next.Twin
