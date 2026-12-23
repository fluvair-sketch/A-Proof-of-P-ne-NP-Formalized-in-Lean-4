import VLReflect

/-!
A data address (i,u) can swap just the i-th physical pair. Only
the local test V i u is read. Seventeen passive coordinates recover
the 19/20 example when there is a single pair.
-/
namespace VerifierLift.Many
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
variable {I U D : Type} [DecidableEq I] [DecidableEq D]
abbrev Address (I U : Type) := Choice (I × U)

def vector (a : I) : Port D I → ℝ
  | .inl _ => 0
  | .inr (i,s) => if a=i then (if s then -1 else 1) else 0
def kick (D : Type) (a : I) : Sq (Port D I) :=
  Matrix.of fun i j => -(vector a i)*vector a j
def change (a : I) : Port D I → Port D I
  | .inl x => .inl x
  | .inr (i,s) => .inr (i,if a=i then !s else s)

omit [DecidableEq D] in
theorem twice (a : I) (i : Port D I) : change a (change a i)=i := by
  rcases i with i|⟨i,b⟩
  · rfl
  · by_cases e : a=i <;> simp [change,e]

theorem swapped (a : I) (i j : Port D I) :
    (1+kick D a) i j=if change a i=j then 1 else 0 := by
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩
  · simp [kick,Matrix.one_apply,change,vector]
  · simp [kick,change,vector]
  · simp [kick,change,vector]
  by_cases e : a=i
  · subst i
    by_cases z : a=j
    · subst j;cases s <;> cases t <;> norm_num [kick,Matrix.one_apply,change,vector]
    · simp [kick,change,vector,z]
  · simp [kick,Matrix.one_apply,change,vector,e]

omit [DecidableEq D] in
theorem thin (a : I) (i j : Port D I) : Thin (kick D a i j) := by
  change Thin (-(vector a i)*vector a j)
  rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩
  · simp [vector,Thin]
  · simp [vector,Thin]
  · simp [vector,Thin]
  simp only [vector]
  split_ifs <;> norm_num [Thin]

def calibration (D I U : Type) [DecidableEq I] [DecidableEq D] :
    Tensor (Port D I) (Address I U)
  | .inl false => 1
  | .inl true => pin D I
  | .inr _ => 1

def motion (D : Type) (V : I → U → Prop) : Tensor (Port D I) (Address I U)
  | .inl _ => 0
  | .inr (i,u) => if V i u then kick D i else 0

def panel (D : Type) [DecidableEq D] (V : I → U → Prop) :=
  calibration D I U + motion D V

theorem local_entry (V : I → U → Prop) (a : I) (u : U) (i j : Port D I) :
    panel D V (.inr (a,u)) i j =
      if (if V a u then change a i else i)=j then 1 else 0 := by
  change (1+(if V a u then kick D a else 0)) i j=_
  by_cases h : V a u
  · rw [ite_eq_left h,ite_eq_left h,swapped]
  · rw [ite_eq_right h,ite_eq_right h,add_zero,Matrix.one_apply]

variable [Fintype I] [Fintype D]

def active (V : I → U → Prop) := Finset.univ.filter fun i => ∃ u, V i u
omit [DecidableEq I] in
theorem activated {V : I → U → Prop} {i : I} :
    i∈active V ↔ ∃ u, V i u := by simp [active]

theorem genuine (V : I → U → Prop) (a : I) (u : U) :
    let M := panel D V (.inr (a,u))
    M*M=1 ∧ M.rank=Fintype.card (Port D I) := by
  let M := panel D V (.inr (a,u))
  have sq : M*M=1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : V a u
    · rw [Finset.sum_eq_single_of_mem (change a i) (Finset.mem_univ _)]
      · simp [M,local_entry,h,twice,Matrix.one_apply]
      · intro k _ ne; simp [M,local_entry,h,Ne.symm ne]
    · simp [M,local_entry,h,Matrix.one_apply]
  have low := Matrix.rank_mul_le_left M M
  rw [sq,Matrix.rank_one] at low
  exact ⟨sq,le_antisymm (Matrix.rank_le_card_width _) low⟩

def hit (V : I → U → Prop) (a : I) : Address I U → ℝ
  | .inl _ => 0
  | .inr (i,u) => if a=i ∧ V i u then 1 else 0

theorem outer (D : Type) (V : I → U → Prop) :
    motion D V=∑ a : ↥(active V), pureT (fun i => -vector a.val i) (vector a.val) (hit V a.val) := by
  funext w
  rw [Finset.sum_apply]
  cases w with
  | inl b => ext i j;simp [motion,Matrix.sum_apply,pureT,hit]
  | inr v =>
    obtain ⟨a,u⟩ := v
    by_cases e : V a u
    · let k : ↥(active V) := ⟨a,activated.mpr ⟨u,e⟩⟩
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
      · ext i j;simp [k,motion,kick,e,pureT,hit]
      · intro t _ ne
        have h : t.val≠a := fun z => ne (Subtype.ext z)
        ext i j;simp [pureT,hit,h]
    · ext i j;simp [motion,Matrix.sum_apply,pureT,hit,e]

theorem upper (D : Type) [Fintype D] [DecidableEq D] (V : I → U → Prop) :
    Width (panel D V) (Fintype.card (Port D I)+(active V).card) ∧
    ∃ z : Joint (panel D V), z.F=0 ∧ z.Z=motion D V ∧ ∀ q,
      z.precise q ∧ z.first.price q=q*Fintype.card (Port D I) ∧ z.second.price q=q*(active V).card ∧
      z.cost q=q*(Fintype.card (Port D I)+(active V).card) := by
  have p : Width (calibration D I U) (Fintype.card (Port D I)) := by
    apply Blocks.diag_width
    intro w i j ne
    rcases w with (_|_)|_ <;> simp [calibration,pin,ne]
  have r : Width (motion D V) (active V).card := by
    rw [outer,← Fintype.card_coe]
    exact width_indexed _ _ _
  have a : OnGrid 1 1 (calibration D I U) := by
    intro w i j
    apply Pencil.grid_of_thin
    rcases w with (_|_)|_
    · by_cases e : i=j <;> simp [calibration,Matrix.one_apply,Thin,e]
    · exact Pencil.thin_pin _ _ _ _
    · by_cases e : i=j <;> simp [calibration,Matrix.one_apply,Thin,e]
  have b : OnGrid 1 1 (motion D V) := by
    rintro (c|⟨i,u⟩) s t
    · exact grid_zero _ _
    · by_cases h : V i u
      · rw [motion,ite_eq_left h];exact Pencil.grid_of_thin (thin _ _ _)
      · rw [motion,ite_eq_right h];exact grid_zero _ _
  exact ⟨p.add r,exact_pair rfl p r a b⟩

end
end VerifierLift.Many
