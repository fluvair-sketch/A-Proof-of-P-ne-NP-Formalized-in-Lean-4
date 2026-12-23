import YSum

/-! Weighted frequency of nontrivial closures. Infimum zero holds
unconditionally, even when each table must meet the same short deadline.
An attained minimum at zero has exactly the strength of P=NP. -/
namespace KnotRoundTrip.Next.FiberSpace
open Complexity BarrierRoundTrip
open Stars (W)
open Register (Gate)
open Thread (Public Built)
open Plain (sound)
open JointLink (linked Y)
open Filter Topology
open scoped Classical ENNReal
noncomputable section

variable {g : W → W} {w : W → ℝ≥0∞}

def event (g : W → W) (w : W → ℝ≥0∞) : Fee :=
  fun x d => if linked Y x (g x) d=0 then 0 else w x

theorem calibration (b : ∀ x, Built x (g x)) (p : ∀ x, 0<w x) : sharp g (event g w) := by
  intro x d s
  have a : (JointLink.Path.walk Y).2≠0 := by decide
  have e : linked Y x (g x) d=0 ↔ Plain.price x (g x) d=1 :=
    (JointLink.connection (b x) s Y).2.1.trans (or_iff_left a)
  rw [event,←Plain.tight (b x),and_iff_right s,←e]
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (p x).ne' ‹_›

theorem small_table (b : ∀ x, Built x (g x)) (k : ℕ) (x : W)
    (f : x.length ≤ k) :
    event g w x (table Register.ideal (2*k+6) x)=0 := by
  have eq : Plain.matching x (g x) (table Register.ideal (2*k+6) x) := by
    intro a m
    have l := Thread.allowed.mp m
    rw [Shores.span] at l
    rw [here (by omega) (by omega),Register.ideal,Thread.marked,Thread.missing (b _)]
  obtain ⟨s,m⟩ := (Plain.tight (b x) _).mpr eq
  exact ite_eq_left ((JointLink.connection (b _) s Y).2.1.mpr (Or.inl m))

theorem linear_infimum (b : ∀ x, Built x (g x)) (finite : ∑' x, w x≠∞)
    (ε : ℝ≥0∞) (e : 0<ε) :
    ∃ D∈fast g, linearly D ∧ amount (event g w) D < ε := by
  have t := ENNReal.tendsto_tsum_compl_atTop_zero finite
  obtain ⟨S,u⟩ := (t.eventually (gt_mem_nhds e)).exists
  let k := S.sup List.length
  let d := table Register.ideal (2*k+6)
  have valid : Register.ideal ∈ reliable g := fun x => (Register.exhaustive (b x)).1
  refine ⟨d,legal valid _,physical _ _,lt_of_le_of_lt ?_ u⟩
  let q : Set W := {x | x∉S}
  change _ ≤ ∑' x : q, w x.val
  rw [amount,tsum_subtype q w]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases m : x∈S
  · have h : x.length ≤ k := Finset.le_sup (f:=List.length) m
    rw [show d=table Register.ideal (2*k+6) from rfl,small_table b _ _ h]
    exact bot_le
  rw [Set.indicator_of_mem (show x∈q from m),event]
  split
  · exact bot_le
  exact le_rfl

theorem extremum (fp : g∈FP) (b : ∀ x, Built x (g x))
    (p : ∀ x, 0<w x) (finite : ∑' x, w x≠∞) :
    IsGLB (achieved g (event g w)) 0 ∧
    (IsLeast (achieved g (event g w)) 0 ↔ P=NP) ∧
    ((∀ D∈fast g, 0<amount (event g w) D) ↔ P≠NP) ∧
    ¬∃ ε : ℝ≥0∞, 0<ε ∧ ∀ D∈fast g, linearly D → ε≤amount (event g w) D := by
  have a : 0∈achieved g (event g w) ↔ P=NP := attained fp b (calibration b p)
  have no : ¬∃ ε : ℝ≥0∞, 0<ε ∧ ∀ D∈fast g, linearly D → ε≤amount (event g w) D := by
    rintro ⟨ε,e,h⟩
    obtain ⟨D,m,short,bound⟩ := linear_infimum b finite _ e
    exact not_lt_of_ge (h D m short) bound
  refine ⟨⟨fun _ _ => bot_le,fun x h => le_of_not_gt fun e =>
    no ⟨x,e,fun D m _ => h (Set.mem_image_of_mem _ m)⟩⟩,
    ⟨fun m => a.mp m.1,fun q => ⟨a.mpr q,fun _ _ => bot_le⟩⟩,?_,no⟩
  constructor
  · intro h eq
    obtain ⟨D,m,t⟩ := a.mpr eq
    exact (h D m).ne' t
  intro sep D m
  exact lt_of_le_of_ne bot_le (fun e => sep (a.mp ⟨D,m,e.symm⟩))

end
end KnotRoundTrip.Next.FiberSpace
