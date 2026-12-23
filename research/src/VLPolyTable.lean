import VLBatch
import VLMoebius

/-! All source words of exactly L bits. The admissible subset
family depends only on possible syntax, never on satisfiability. -/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Finset Complexity Complexity.SAT
open DefectTensor (Axis)
open Source (Word)
open Tables (Index)
open Area (used)
variable {L : ℕ}

def possible (L : ℕ) (s : SetN) :=
  ∃ φ : CNF, φ.Is3CNF ∧ φ.encode.length = L ∧ s ⊆ used φ
def faces (L : ℕ) := (range (L+1)).powerset.filter (possible L)
abbrev Key (L : ℕ) := ↥(faces L)
def dimension (L : ℕ) := 19 + (faces L).card

theorem bounded (φ : CNF) : used φ ⊆ range (φ.encode.length+1) := by
  intro i hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  obtain ⟨c,hc,mem⟩ := List.mem_flatten.mp hl
  exact mem_range.mpr (Nat.lt_succ_of_le ((Clause.var_le_maxVar mem).trans
    ((CNF.clause_maxVar_le_maxVar hc).trans φ.maxVar_le_encode_length)))

theorem mem_faces (s : SetN) : s ∈ faces L ↔ possible L s := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨φ,legal,rfl,sub⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (sub.trans (bounded φ)),φ,legal,rfl,sub⟩

def pattern (w : Index L) := (range (L+1)).filter fun i => Assignment.get w.val i = true
def sample (L : ℕ) (s : SetN) : Index L :=
  ⟨List.ofFn (fun i : Fin (L+1) => decide (i.val ∈ s)),
    mem_keySet.mpr ⟨by rw [List.length_ofFn],trivial⟩⟩

theorem sample_get (s : SetN) (i : ℕ) (le : i < L+1) :
    Assignment.get (sample L s).val i = decide (i ∈ s) :=
  Area.wordGet (fun j : Fin (L+1) => decide (j.val ∈ s)) ⟨i,le⟩

theorem restored {s : SetN} (sub : s ⊆ range (L+1)) : pattern (sample L s) = s := by
  ext i
  rw [pattern,mem_filter]
  constructor
  · rintro ⟨le,h⟩
    rw [sample_get s i (mem_range.mp le)] at h
    exact of_decide_eq_true h
  · intro hi
    exact ⟨sub hi,by rw [sample_get s i (mem_range.mp (sub hi)),decide_eq_true hi]⟩

def eval (z : Axis L) (w : Index L) : ℝ :=
  if ThreeSAT.Witness (List.ofFn z) w.val then 1 else 0

theorem eval_formula {z : Axis L} {φ : CNF} (legal : φ.Is3CNF)
    (eq : List.ofFn z = φ.encode) (w : Index L) :
    eval z w = if CNF.eval w.val φ = true then 1 else 0 := by
  have iff' : ThreeSAT.Witness (List.ofFn z) w.val ↔ CNF.eval w.val φ = true := by
    constructor
    · rintro ⟨⟨ψ,e,_,ok⟩,_⟩
      have he := CNF.encode_injective (eq.symm.trans e)
      subst ψ
      exact ok
    · intro yes
      exact ⟨⟨φ,eq,by rw [List.length_ofFn];exact (mem_keySet.mp w.property).1,yes⟩,
        eq.symm ▸ (ThreeSAT.Syntax.encode_mem_language_iff φ).mpr legal⟩
  unfold eval
  simp only [iff']

theorem used_lt {z : Axis L} {φ : CNF} (eq : List.ofFn z = φ.encode)
    {j : ℕ} (hj : j ∈ used φ) : j < L+1 := by
  have le := mem_range.mp (bounded φ hj)
  rwa [← eq,List.length_ofFn] at le

theorem agree_value {z : Axis L} {φ : CNF} (legal : φ.Is3CNF)
    (eq : List.ofFn z = φ.encode) {w u : Index L}
    (ag : ∀ j ∈ used φ, Assignment.get w.val j = Assignment.get u.val j) :
    eval z w = eval z u := by
  rw [eval_formula legal eq,eval_formula legal eq]
  have e := Area.agree φ u.val w.val ag
  simp only [e]

def coef (z : Axis L) (s : SetN) := diff s (fun t => eval z (sample L t))
def mon (s : SetN) (w : Index L) : ℝ := if s ⊆ pattern w then 1 else 0

theorem outside_face (z : Axis L) (s : SetN) (bad : s ∉ faces L) : coef z s = 0 := by
  by_cases sat : List.ofFn z ∈ ThreeSAT.language
  · obtain ⟨φ,eq,legal,_⟩ := sat
    have len : φ.encode.length = L := by rw [← eq,List.length_ofFn]
    have ns : ¬ s ⊆ used φ := fun sub => bad ((mem_faces s).mpr ⟨φ,legal,len,sub⟩)
    obtain ⟨i,hi,absent⟩ := not_subset.mp ns
    apply outside hi
    intro t
    apply agree_value legal eq
    intro j hj
    have ne : j ≠ i := fun e => absent (e ▸ hj)
    rw [sample_get _ j (used_lt eq hj),sample_get _ j (used_lt eq hj)]
    simp [ne]
  · have no (w : Index L) : eval z w = 0 := ite_eq_right (fun h =>
      sat ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩))
    simp [coef,diff,no]

theorem exact_sample (z : Axis L) (w : Index L) :
    eval z (sample L (pattern w)) = eval z w := by
  by_cases sat : List.ofFn z ∈ ThreeSAT.language
  · obtain ⟨φ,eq,legal,_⟩ := sat
    apply agree_value legal eq
    intro j hj
    have lt := used_lt eq hj
    rw [sample_get _ j lt]
    simp [pattern,lt]
  · have no (w : Index L) : eval z w = 0 := ite_eq_right (fun h =>
      sat ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,h⟩))
    rw [no,no]

theorem expansion (z : Axis L) (w : Index L) :
    eval z w = ∑ s : Key L, coef z s.val * mon s.val w := by
  classical
  let p := pattern w
  have h : (faces L).filter (fun s => s ⊆ p) ⊆ p.powerset :=
    fun s hs => mem_powerset.mpr (mem_filter.mp hs).2
  have step : ∑ s ∈ (faces L).filter (fun s => s ⊆ p), coef z s =
      ∑ s ∈ p.powerset, coef z s := by
    apply sum_subset h
    intro s hs no
    exact outside_face z s fun mem => no (mem_filter.mpr ⟨mem,mem_powerset.mp hs⟩)
  have eq : (∑ s ∈ p.powerset, coef z s) = eval z w :=
    (inversion p (fun t => eval z (sample L t))).trans (exact_sample z w)
  symm
  refine Eq.trans ?_ (step.trans eq)
  refine (Finset.sum_attach (faces L) (fun s => coef z s * mon s w)).trans ?_
  rw [Finset.sum_filter]
  simp [mon,p]

end
end VerifierLift.Zeta
