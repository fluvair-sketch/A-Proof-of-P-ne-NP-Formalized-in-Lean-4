import VLAnchorInterval

/-!
For each missed anchor take one *pair* of columns, its known public
address and a hidden address in its own interval. All these contrasts
can be taken at once and give an identity matrix. This is rank, not
the count of nonzero entries, and the program need not be reversible.
-/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Loop (live H Prow name indicator errors debt)
open Source (Word)
variable {m : ℕ} {a b w v x y : Word} {I K : Type} [Fintype I] [Fintype K]

theorem equal_cols (h : Interval m y a w) (vf : ¬hidden m y v) :
    Prow y v a ↔ Prow y v w := by
  obtain ⟨ha,hw,lt,_,range'⟩ := h
  refine ⟨fun ok => ⟨hw,ok.2.1,lt.le.trans ok.2.2⟩,fun ok => ?_⟩
  have actual := (Loop.public_answer y v).mp ⟨w,ok⟩
  exact ⟨ha,ok.2.1,le_of_not_gt (fun t => vf (range' _ actual ok.2.2 t))⟩

theorem contrast (h : Interval m y a w) (vb : live y b) (pub : ¬hidden m y b) :
    indicator (H y b w)-indicator (H y b a)=if b=a then 1 else 0 := by
  obtain ⟨ha,hw,lt,_,range'⟩ := h
  by_cases eq : b=a
  · subst b
    have z : ¬H y a a := fun t => lt_irrefl _ (t.2.resolve_left ha.2).2
    have o : H y a w := ⟨hw,Or.inr ⟨ha.1,lt⟩⟩
    simp [indicator,o,z]
  have same : H y b w ↔ H y b a := by
    constructor
    · intro yes
      have wlt := (yes.2.resolve_left vb.2).2
      have bound : a ≤ b := le_of_not_gt (fun low => pub (range' _ vb wlt.le low))
      exact ⟨ha,Or.inr ⟨vb.1,lt_of_le_of_ne bound (Ne.symm eq)⟩⟩
    · intro yes
      exact ⟨hw,Or.inr ⟨vb.1,lt.trans (yes.2.resolve_left vb.2).2⟩⟩
  rw [propext same,sub_self,ite_eq_right eq]

theorem minor [DecidableEq I] [DecidableEq K] (M : Matrix I I ℝ) (r c d : K → I)
    (id' : ∀ i j, M (r i) (c j)-M (r i) (d j)=if i=j then 1 else 0) :
    Fintype.card K ≤ M.rank := by
  let V : Matrix I K ℝ := Matrix.of fun k j =>
    (if k=c j then 1 else 0)-(if k=d j then 1 else 0)
  have eq : M.submatrix r id*V=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply,← id']
    simp [V,mul_sub,Finset.sum_sub_distrib]
  have lo := (Matrix.rank_mul_le_left _ V).trans (Matrix.rank_submatrix_le M r id)
  rwa [eq,Matrix.rank_one] at lo

theorem floor (f : Word → Word) (r w : K → Word)
    (valid : ∀ i, Interval m y (r i) (w i)) (inj : Function.Injective r)
    (fails : ∀ i, ¬hidden m y (f (pair y (r i)))) :
    Fintype.card K ≤ debt f y := by
  apply minor (errors f y) (name y ∘ r) (name y ∘ r) (name y ∘ w)
  intro i j
  have vi := valid i
  have vj := valid j
  simp only [Function.comp_apply]
  rw [Loop.charged_entries _ vi.1.1.1 vj.1.1.1,
    Loop.charged_entries _ vi.1.1.1 vj.2.1.1.1,propext (equal_cols vj (fails i))]
  have e := contrast vj vi.1 vi.2.2.2.1
  simp only [inj.eq_iff] at e
  rw [← e]
  ring

def asks (m : ℕ) (x t : Word) := pair (board m x) (anchor (board m x) t)
def hit (f : Word → Word) (m : ℕ) (x t : Word) := hidden m (board m x) (f (asks m x t))

theorem independent (f : Word → Word) (sat : x ∈ SAT.language)
    (t : K → Word) (size : ∀ i, (t i).length=m) (inj : Function.Injective t)
    (fail : ∀ i, ¬hit f m x (t i)) : Fintype.card K ≤ debt f (board m x) := by
  choose w hw using (fun i => block sat (size i))
  have distinct : Function.Injective (fun i => anchor (board m x) (t i)) :=
    fun i j e => inj (injective _ ((size i).trans (size j).symm) e)
  exact floor f _ _ hw distinct fail

theorem some_hit (f : Word → Word) (sat : x ∈ SAT.language) {n : ℕ}
    (enough : debt f (board m x)<n) (space : n≤2^m) :
    ∃ i < n, hit f m x (Nat.toBitsLE m i) := by
  let t := fun i : Fin n => Nat.toBitsLE m i.val
  have inj : Function.Injective t := by
    intro i j eq
    have h := congrArg Nat.fromBitsLE eq
    simp only [t,Nat.fromBitsLE_toBitsLE (i.isLt.trans_le space),
      Nat.fromBitsLE_toBitsLE (j.isLt.trans_le space)] at h
    exact Fin.ext h
  by_contra none
  have bad (i : Fin n) : ¬hit f m x (t i) := fun h => none ⟨i.val,i.isLt,h⟩
  have r := independent f sat t (fun _ => Nat.length_toBitsLE _ _) inj bad
  rw [Fintype.card_fin] at r
  exact not_lt_of_ge r enough

end
end VerifierLift.Anchor
