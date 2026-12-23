import OracleCantor

/-! Every countable union of closed subsets of Cantor space can
be realized as the equality locus in an explicitly continuous
oracle family. All short answers prescribed in advance are kept. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Filter Topology
variable (C : ℕ → Set Stream) (a : Stream)

theorem increasing : Monotone (stageIndex C a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [stageIndex]
  split <;> omega

theorem bounded {k : ℕ} (p : a∈C k) (n : ℕ) : stageIndex C a n≤k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [stageIndex]
    by_cases e : stageIndex C a n=k
    · rw [e,ite_eq_left (show admits (C k) a (n+1) from ⟨a,p,fun _ _ => rfl⟩)]
    split <;> omega

theorem escapes (p : ¬finiteOn (pulses C a)) (k : ℕ) : ∃ n, k≤stageIndex C a n := by
  unfold finiteOn at p;push Not at p
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨j,t⟩ := ih
    obtain ⟨n,l,e⟩ := p j
    have d : stageIndex C a (n+1)≠stageIndex C a n := by
      intro h;exact e (by simp [pulses,h])
    have s := t.trans (increasing C a l)
    have t : stageIndex C a n < stageIndex C a (n+1) :=
      lt_of_le_of_ne (increasing C a (Nat.le_succ n)) d.symm
    exact ⟨n+1,s.trans_lt t⟩

theorem prefix_limit {S : Set Stream} (h : IsClosed S) (p : ∀ n, admits S a n) : a∈S := by
  choose b v u using p
  have lim : Tendsto b atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun n t => u n _ t)
  exact h.mem_of_tendsto lim (Eventually.of_forall v)

theorem membership (h : ∀ k, IsClosed (C k)) :
    finiteOn (pulses C a) ↔ ∃ i, a∈C i := by
  refine ⟨?_,?_⟩
  · rintro ⟨k,z⟩
    have d (n) (r : k≤n) : stageIndex C a (n+1)=stageIndex C a n := by
      have v := z n r
      simpa only [pulses,decide_eq_false_iff_not,not_not] using v
    have same (n) (r : k≤n) : stageIndex C a n=stageIndex C a k := by
      induction r with
      | refl => rfl
      | @step j u ih => exact (d j u).trans ih
    refine ⟨_,prefix_limit a (h (stageIndex C a k)) ?_⟩
    intro n
    let m := max k n
    have q : admits (C (stageIndex C a m)) a (m+1) := by
      have e := d m (le_max_left _ _)
      rw [stageIndex] at e
      split at e
      · assumption
      omega
    rw [same m (le_max_left _ _)] at q
    obtain ⟨b,v,u⟩ := q
    exact ⟨b,v,fun i t => u i (by unfold m;omega)⟩
  rintro ⟨i,r⟩
  by_contra n
  obtain ⟨k,e⟩ := escapes C a n (i+1)
  exact (Nat.not_succ_le_self i) (e.trans (bounded C a r k))

theorem universal {S : Set Stream} (u : unionClosed S) {U T : BooleanOracle}
    (m : ℕ) (p : exposes U T) :
    ∃ F : Stream → BooleanOracle, Continuous F ∧ causal F ∧
      (∀ x, F x∈extendsAt U T m) ∧
      (∀ x, Classes (F x) ↔ x∈S) ∧
      (∀ x, probe (F x)∈det (F x) ↔ x∈S) ∧
      (∀ x, x∉S → ∀ j n, ∃ k>n, misses j k (F x)) := by
  obtain ⟨D,c,t⟩ := u
  let s := seed m p
  let F := fun x => limit s (pulses D x)
  have dep : causal F := fun _ _ _ h => control s (pulse_dep D h)
  have mem (x) : finiteOn (pulses D x) ↔ x∈S := (membership D x c).trans (t _).symm
  refine ⟨F,is_continuous dep,dep,fun x => limit_in _ p _,?_,?_,?_⟩
  · exact fun x => (classification _ _).1.trans (mem x)
  · exact fun x => (classification _ _).2.1.trans (mem x)
  exact fun x no => errors s (pulses D x) (mt (mem x).mp no)

end
end KnotRoundTrip.Next.OracleControl
