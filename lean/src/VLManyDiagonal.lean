import VLManyFold

/-!
The very same integral involution as in the single 20/19
calibration turns a partial simultaneous permutation into the
nilpotent shear. The extracted diagonal has one pivot per active
test, regardless of the number of failing words for that test.
-/
namespace VerifierLift.Many
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin)
open Pencil (a b c)
variable {D I U : Type} [DecidableEq D] [DecidableEq I] {S : Finset I}
  {V : I → U → Prop}

def data (S : Finset I) : Sq I := Matrix.of fun i j => if i=j ∧ i∈S then 1 else 0

omit [DecidableEq D] in
theorem small (S : Finset I) (i j : I) : Thin (data S i j) := by
  rw [data,Matrix.of_apply];split <;> simp [Thin]

theorem block (D : Type) (S : Finset I) (i j : I) (s t : Bool) :
    (∑ k : ↥S, kick D k.val (.inr (i,s)) (.inr (j,t))) =
      if i=j ∧ i∈S then (if s=t then -1 else 1) else 0 := by
  by_cases mem : i∈S
  · let k : ↥S := ⟨i,mem⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · by_cases eq : i=j
      · subst j;cases s <;> cases t <;> norm_num [k,kick,vector,mem]
      · simp [k,kick,vector,eq]
    · intro l _ ne
      have eq : l.val≠i := fun z => ne (Subtype.ext z)
      simp [kick,vector,eq]
  · rw [ite_eq_right (fun z => mem z.2)]
    exact Finset.sum_eq_zero fun k _ => by
      have e : k.val≠i := fun h => mem (h ▸ k.property)
      simp [kick,vector,e]

theorem collapse (w : ↥S → U) (valid : ∀ i, V i.val (w i)) :
    collect S w (panel D V) c = 1 + ∑ i : ↥S, kick D i.val := by
  ext i j
  rw [coordinate,Matrix.add_apply,Matrix.sum_apply]
  have h : panel D V (.inl false)=1 := by
    change (1:Sq (Port D I))+0=1;rw [add_zero]
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (1+(if V k.val (w k) then kick D k.val else 0)) i j -
    (1 : Sq (Port D I)) i j=_
  rw [ite_eq_left (valid k),Matrix.add_apply,add_sub_cancel_left]

set_option maxHeartbeats 700000 in
theorem measure (w : ↥S → U) (valid : ∀ i, V i.val (w i)) :
    Reflect.across (collect S w (panel D V))=Pencil.encode D (data S) := by
  have x : collect S w (panel D V) a=1 := by
    change (1:Sq (Port D I))+0=1;rw [add_zero]
  have y : collect S w (panel D V) b=pin D I := by
    change pin D I+0=pin D I;rw [add_zero]
  have z := collapse (D:=D) w valid
  have la := (Pencil.marks (D:=D) (data S)).1
  have lb := (Pencil.marks (D:=D) (data S)).2.1
  have lc : Pencil.encode D (data S) c=1+Pencil.twist D (data S) := rfl
  funext l
  rcases l with (_|_)|⟨⟩
  · change Reflect.across _ a=Pencil.encode _ _ a
    ext i j
    rw [Reflect.apply,x,y,la]
    by_cases e : i=j
    · subst j;by_cases f : head i <;> norm_num [Reflect.flip,pin,f,Matrix.one_apply]
    · simp [Reflect.flip,pin,e]
  · change Reflect.across _ b=Pencil.encode _ _ b
    ext i j
    rw [Reflect.apply,y,lb]
    by_cases e : i=j
    · subst j;by_cases f : head i <;> norm_num [Reflect.flip,pin,f]
    · simp [Reflect.flip,pin,e]
  · change Reflect.across _ c=Pencil.encode _ _ c
    ext i j
    rw [Reflect.apply,z,y,lc,Matrix.add_apply,Matrix.add_apply,Matrix.sum_apply]
    rcases i with i|⟨i,s⟩ <;> rcases j with j|⟨j,t⟩
    · simp [Reflect.flip,head,kick,vector,pin,Pencil.twist]
    · simp [Reflect.flip,head,kick,vector,pin,Pencil.twist]
    · cases s <;> simp [Reflect.flip,head,kick,vector,pin,Pencil.twist]
    rw [block]
    by_cases e : i=j
    · subst j;by_cases f : i∈S <;> cases s <;> cases t <;>
        norm_num [Reflect.flip,head,pin,Matrix.one_apply,Pencil.twist,data,f]
    · cases s <;> cases t <;> simp [Reflect.flip,head,pin,Pencil.twist,data,e]

variable [Fintype I]

theorem dual (S : Finset I) : Lattice.Dual (data S) (↥S) 1 := by
  apply Lattice.from_minor (r:=Subtype.val) (c:=Subtype.val) Subtype.val_injective
  refine ⟨1,?_,?_⟩
  · rw [Matrix.mul_one]
    ext i j
    simp [data,i.property,Matrix.one_apply]
  · intro i j
    rw [Matrix.one_apply]
    split
    · exact Lattice.one le_rfl
    · exact Lattice.zero 1

end
end VerifierLift.Many
