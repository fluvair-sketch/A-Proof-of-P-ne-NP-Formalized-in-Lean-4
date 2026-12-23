import VLSigns

/-! Integer source and witness functionals with exact Kronecker pairing. -/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Finset Complexity Complexity.SAT
open DefectTensor (Axis)
open Area (used)
open Tables (Index)
variable {L : ℕ}

def writeAxis (L : ℕ) (φ : CNF) : Axis L :=
  if e : φ.encode.length=L then (Area.recode _ e).choose else fun _ => false

theorem write_ok {φ : CNF} (e : φ.encode.length = L) : List.ofFn (writeAxis L φ) = φ.encode := by
  rw [writeAxis,dite_eq_left e]
  exact (Area.recode _ e).choose_spec

def fill (s u : SetN) (b : ↥(u \ s) → Bool) (i : ℕ) :=
  if h : i ∈ u \ s then b ⟨i,h⟩ else true

def reading (s u : SetN) (w : Index L) := fun i : ↥(u \ s) => Assignment.get w.val i.val

theorem match_rest {s : SetN} {φ : CNF} (sub : s ⊆ used φ) (e : φ.encode.length=L)
    (w : Index L) (b : ↥(used φ \ s) → Bool) :
    agrees w.val (fill s (used φ) b) φ ↔ s ⊆ pattern w ∧ b = reading s (used φ) w := by
  constructor
  · intro h
    constructor
    · intro i hi
      have range := bounded φ (sub hi)
      rw [e] at range
      have no : i ∉ used φ \ s := by simp [hi]
      exact mem_filter.mpr ⟨range,(h i (sub hi)).trans (by simp [fill,no])⟩
    · funext i
      have eq := h i.val (mem_sdiff.mp i.property).1
      rw [fill,dite_eq_left i.property] at eq
      exact eq.symm
  · rintro ⟨cover,rfl⟩ i hi
    by_cases hs : i ∈ s
    · have no : i ∉ used φ \ s := by simp [hs]
      rw [fill,dite_eq_right no]
      exact (mem_filter.mp (cover hs)).2
    · rw [fill,dite_eq_left (mem_sdiff.mpr ⟨hi,hs⟩)]
      rfl

def sourceProbe (L : ℕ) (s : SetN) (φ : CNF) : Obs (Axis L) :=
  Obs.total fun b : ↥(used φ \ s) → Bool =>
    (isolate (fill s (used φ) b) φ).along (writeAxis L)

theorem source_mass (L : ℕ) (s : SetN) (φ : CNF) : (sourceProbe L s φ).mass =
    2^((used φ \ s).card + φ.length) := by
  change (∑ b : ↥(used φ \ s) → Bool, (isolate (fill s (used φ) b) φ).mass) = _
  simp only [isize,sum_const,card_univ,smul_eq_mul,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe,pow_add]

theorem source_act {s : SetN} {φ : CNF} (legal : φ.Is3CNF) (e : φ.encode.length=L)
    (sub : s ⊆ used φ) (w : Index L) :
    (sourceProbe L s φ).fn (fun x => eval x w) = mon s w := by
  have iso (b : ↥(used φ \ s) → Bool) :
      (isolate (fill s (used φ) b) φ).fn (fun ψ => eval (writeAxis L ψ) w) =
        if s ⊆ pattern w ∧ b = reading s (used φ) w then 1 else 0 := by
    have a := isolate_act (fill s (used φ) b) w legal
      (fun ψ => eval (writeAxis L ψ) w) 1
      (fun _ hψ len => eval_formula hψ (write_ok (len.trans e)) w)
    simpa only [match_rest sub e w b] using a
  rw [sourceProbe,Obs.at_total]
  simp only [Obs.at_along,iso]
  rw [sum_eq_single_of_mem (reading s (used φ) w) (mem_univ _)]
  · simp [mon]
  · intro b _ ne
    simp [ne]

def baseFormula (s : Key L) := ((mem_faces s.val).mp s.property).choose

theorem layout (s : Key L) :
    (baseFormula s).Is3CNF ∧ (baseFormula s).encode.length=L ∧ s.val ⊆ used (baseFormula s) :=
  ((mem_faces s.val).mp s.property).choose_spec

def A (s : Key L) := sourceProbe L s.val (baseFormula s)

theorem A_act (s : Key L) (w : Index L) :
    (A s).fn (fun x => eval x w) = mon s.val w :=
  source_act (layout s).1 (layout s).2.1 (layout s).2.2 w

private theorem pm (n : ℕ) : (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih => rcases ih with e|e <;> simp [pow_succ,e]

def B (t : Key L) : Obs (Index L) :=
  Obs.total fun u : ↥t.val.powerset =>
    Obs.sign _ (pm (t.val.card-u.val.card)) (Obs.point (sample L u.val))

theorem B_mass (t : Key L) : (B t).mass = 2^t.val.card := by
  change (∑ _ : ↥t.val.powerset, 1 : ℕ) = _
  simp

theorem B_act (t : Key L) (f : Index L → ℝ) :
    (B t).fn f = diff t.val (fun u => f (sample L u)) := by
  rw [B,Obs.at_total,diff]
  simp only [Obs.at_sign,Obs.at_point]
  exact Finset.sum_attach _ (fun u => (-1:ℝ)^(t.val.card-u.card) * f (sample L u))

theorem identity (s t : Key L) :
    (B t).fn (fun w => (A s).fn fun x => eval x w) = if s=t then 1 else 0 := by
  simp only [A_act,B_act]
  have e : diff t.val (fun u => mon s.val (sample L u)) =
      diff t.val (fun u => if s.val ⊆ u then 1 else 0) := by
    apply sum_congr rfl
    intro u mem
    have sub := (mem_powerset.mp mem).trans (mem_powerset.mp (mem_filter.mp t.property).1)
    simp only [mon,restored sub]
  rw [e,dual]
  simp

end
end VerifierLift.Zeta
