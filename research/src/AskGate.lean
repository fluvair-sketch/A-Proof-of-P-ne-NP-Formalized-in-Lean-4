import CircuitCore
import ShortParity
import Corner
import QueryBound

/-!
# Ask the same circuit whether it can spare a gate

The universal predicate ranges over original inputs and witnesses, not over a
new obligation to report hidden wires. A counterexample is a *solvable* input
with a witness and a failing recomputed output. Inputs admitting either value
at the intervened site need not retain the old gate. No time class axiom.
-/
namespace GateSelf.Site
variable {n o k : ℕ} (s : Site n o k) (R : Vec n → Vec o → Prop)

def Critical (x : Vec n) : Prop :=
  (∃ w, R x w) ∧ ¬ R x (s.flipped x)

noncomputable def criticalBit (x : Vec n) : Bool := by
  classical
  exact decide (s.Critical R x)

theorem bit_true (x : Vec n) : s.criticalBit R x = true ↔ s.Critical R x := by
  classical
  simp [criticalBit]

def Fits (a : Wire k) : Prop :=
  ∀ x, s.Critical R x → Wire.eval a (s.pre.run x) = s.product x

def Fails (a : Wire k) (x : Vec n) : Prop :=
  ∃ w, R x w ∧ ¬ R x ((s.bypass a).run x)

/-- A solver need only answer this single quantified question to test a site. -/
def Replaceable : Prop :=
  ∃ a : Wire k, ∀ x w, R x w → R x ((s.bypass a).run x)

private theorem binary_alt (u v : F) (h : u ≠ v) : u = 1 - v := by
  have bit (z : F) : z = 0 ∨ z = 1 := by
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    apply (ZMod.val_eq_one (by decide : 1 < 2) z).mp
    exact Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt z)) (ZMod.val_pos.mpr hz)
  rcases bit u with rfl | rfl <;> rcases bit v with rfl | rfl <;> simp_all

theorem failure_iff (ok : Net.Solves R s.original) (a : Wire k) (x : Vec n) :
    s.Fails R a x ↔ s.Critical R x ∧ Wire.eval a (s.pre.run x) ≠ s.product x := by
  have alt (hne : Wire.eval a (s.pre.run x) ≠ s.product x) :
      (s.bypass a).run x = s.flipped x := by
    rw [s.run_bypass, binary_alt _ _ hne]; rfl
  constructor
  · rintro ⟨w,hw,hbad⟩
    have dne : Wire.eval a (s.pre.run x) ≠ s.product x := by
      intro he
      apply hbad
      rw [s.run_bypass,he,← s.run_original]
      exact ok x w hw
    rw [alt dne] at hbad
    exact ⟨⟨⟨w,hw⟩,hbad⟩,dne⟩
  · rintro ⟨⟨⟨w,hw⟩,bad⟩,hne⟩
    exact ⟨w,hw,by rw [alt hne]; exact bad⟩

theorem bypass_iff (ok : Net.Solves R s.original) (a : Wire k) :
    Net.Solves R (s.bypass a) ↔ s.Fits R a := by
  constructor
  · intro h x hc
    by_contra ne
    obtain ⟨w,hw,bad⟩ := (s.failure_iff R ok a x).mpr ⟨hc,ne⟩
    exact bad (h x w hw)
  · intro h x w hw
    by_contra bad
    obtain ⟨hc,ne⟩ := (s.failure_iff R ok a x).mp ⟨w,hw,bad⟩
    exact ne (h x hc)

theorem essential_iff (ok : Net.Solves R s.original) :
    ¬ s.Replaceable R ↔ AuditReplay.Essential (s.criticalBit R) s.prior s.product := by
  apply not_congr
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun x hs => (s.bypass_iff R ok a).mp h x ((s.bit_true R x).mp hs)⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(s.bypass_iff R ok a).mpr (fun x hx => h x ((s.bit_true R x).mpr hx))⟩

/-- A minimum correct circuit has no successful local bypass, including
bypasses that change the selected output on some solvable inputs. -/
theorem of_minimum (hmin : Net.Minimum R s.original) : ¬ s.Replaceable R := by
  rintro ⟨a,ha⟩
  have c := hmin.2 (s.bypass a) ha
  have d := s.cost_bypass a
  omega

/-- No bound is assumed on the number of relevant inputs. -/
def Cert (S : Finset (Vec n)) : Prop :=
  (∀ x ∈ S, s.Critical R x) ∧
  (∀ j, ∑ x ∈ S, s.prior j x = 0) ∧ (∑ x ∈ S, s.product x) = 1

theorem eval_even (S : Finset (Vec n)) (hc : s.Cert R S) (a : Wire k) :
    ∑ x ∈ S, Wire.eval a (s.pre.run x) = 0 := by
  change ∑ x ∈ S, ∑ j, a j * s.prior j x = 0
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum,hc.2.1 j,mul_zero]

theorem certificate_iff (ok : Net.Solves R s.original) :
    ¬ s.Replaceable R ↔ ∃ S : Finset (Vec n), S.card ≤ k + 2 ∧ s.Cert R S := by
  classical
  constructor
  · intro he
    obtain ⟨t,supp,hz,ho⟩ := AuditReplay.separate (s.criticalBit R) s.prior s.product
      ((s.essential_iff R ok).mp he)
    obtain ⟨S,bd,sub,even,odd⟩ := ShortParity.thin s.prior s.product t hz ho
    rw [Fintype.card_fin] at bd
    refine ⟨S,bd,fun x hx => (s.bit_true R x).mp ?_,even,odd⟩
    cases h : s.criticalBit R x with
    | true => rfl
    | false => exact (sub x hx (supp x h)).elim
  · rintro ⟨S,_,hc⟩ ⟨a,ha⟩
    have hz := s.eval_even R S hc a
    have eq : ∑ x ∈ S, Wire.eval a (s.pre.run x) = ∑ x ∈ S, s.product x :=
      Finset.sum_congr rfl fun x hx => (s.bypass_iff R ok a).mp ha x (hc.1 x hx)
    exact zero_ne_one (hz.symm.trans (eq.trans hc.2.2))

/-- All four leg configurations occur an odd number of times, so at least
four genuinely sensitive inputs are necessary. -/
theorem corners (S : Finset (Vec n)) (hc : s.Cert R S) :
    4 ≤ S.card ∧ ∀ a b : F, ∑ x ∈ S,
      Corner.flag (Wire.eval s.l (s.pre.run x)) a *
      Corner.flag (Wire.eval s.r (s.pre.run x)) b = 1 := by
  have h0 : (∑ _x ∈ S, (1:F)) = 0 := by simpa only [prior,push_zero] using hc.2.1 0
  have hl := s.eval_even R S hc s.l
  have hr := s.eval_even R S hc s.r
  exact ⟨Corner.four_le_card S _ _ h0 hl hr hc.2.2,Corner.odd S _ _ h0 hl hr hc.2.2⟩

/-- Counterexample-driven search bound, in calls that return a real witness. -/
theorem failures_bound (ok : Net.Solves R s.original) {m : ℕ} (a : Fin m → Wire k)
    (x : Fin m → Vec n) (old : ∀ i j, j < i → Wire.eval (a i) (s.pre.run (x j)) = s.product (x j))
    (bad : ∀ i, s.Fails R (a i) (x i)) : m ≤ k+2 := by
  have h := QueryBound.counterexamples_le_card_add_one s.prior s.product a x old
    (fun i => ((s.failure_iff R ok (a i) (x i)).mp (bad i)).2)
  rw [Fintype.card_fin] at h
  exact h

/-- Every gate of a minimum circuit gets its own short certificate. -/
theorem all_minimum (C : Net o n) (hm : Net.Minimum R C) (i : ℕ) (hi : i < C.cost) :
    ∃ k, ∃ s : Site n o k, s.original = C ∧ s.pre.len = i ∧
      ∃ S : Finset (Vec n), 4 ≤ S.card ∧ S.card ≤ n+i+2 ∧ s.Cert R S := by
  obtain ⟨k,s,rfl,hlen⟩ := locate C i hi
  obtain ⟨S,bd,hc⟩ := (s.certificate_iff R hm.1).mp (s.of_minimum R hm)
  rw [s.pre.registers,hlen] at bd
  exact ⟨k,s,rfl,hlen,S,(s.corners R S hc).1,bd,hc⟩

end GateSelf.Site
