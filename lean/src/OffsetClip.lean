import OffsetCore

/-! A uniform coordinatewise decoder for the entire neighborhood.
At unresolved coordinates the proof keeps an arbitrary feasible
point's actual coordinate. Only its projection is returned. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

def move (a b : ℝ) := clamp ((b-a)/(1-2*a))
theorem low {a b : ℝ} (h : a<1/2) (p : b≤a) : move a b=0 :=
  Flags.start (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (by linarith))
theorem high {a b : ℝ} (h : a<1/2) (p : 1-a≤b) : move a b=1 :=
  Flags.stop ((le_div_iff₀ (by linarith : 0<1-2*a)).mpr (by linarith))
theorem free {b : ℝ} (u : Flags.unit b) : move 0 b=b := by
  rw [move,sub_zero,mul_zero,sub_zero,div_one,clamp,min_eq_right u.2,max_eq_right u.1]

def decode (r p : Space) : Space := fun i =>
  if r i<1/2 then move (r i) (p i) else 1/2
def fit (r p q : Space) : Space := fun i =>
  if r i<1/2 then move (r i) (p i) else q i
theorem visible (r p q : Space) : view r (fit r p q)=decode r p := by
  funext i;unfold view fit decode;split <;> rfl
theorem c_decode (r : Space) : Continuous (decode r) := by
  apply continuous_pi
  intro i
  unfold decode move
  split
  · exact Flags.clip.comp (((continuous_apply i).sub continuous_const).div_const _)
  exact continuous_const

theorem legal (u : unit q) (h : near r p q) :
    unit (fit r p q) ∧ respects r q (fit r p q) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i a => ?_⟩
  · rw [fit];split
    · exact Flags.bounded _
    exact u _
  · have b := abs_le.mp (h i)
    rw [fit]
    split
    · rename_i v
      exact ⟨fun e => low v (by linarith),fun e => high v (by linarith)⟩
    exact ⟨id,id⟩
  have l := h i
  rw [a,abs_nonpos_iff,sub_eq_zero] at l
  rw [fit,a,l,ite_eq_left (by norm_num : (0:ℝ)<1/2),free (u i)]

theorem old_face (v : Good S r) (u : q∈S) (p0 : near r p q) : fit r p q∈S :=
  v.closed _ u _ (legal (v.bounded _ u) p0).1 (legal (v.bounded _ u) p0).2

theorem read (v : Good S r) (h : p∈tube S r) : decode r p∈shadow S r := by
  obtain ⟨_,q,l,m⟩ := h
  exact ⟨_,old_face v l m,visible _ _ _⟩

theorem pull (v : Good S r) (h : p∈tube S r) (t : I) : line p (decode r p) t∈tube S r := by
  obtain ⟨u,q,l,m⟩ := h
  have k := legal (v.bounded _ l) m
  have a := measured v (old_face v l m)
  rw [visible] at a
  exact ⟨(along u a.1 t).1,_,segment v l (v.bounded _ l) k.1 (ident _ _) k.2 t,combine m a.2 t⟩

theorem stay (v : Good S r) (h : p∈shadow S r) (t : I) :
    line p (decode r p) t∈shadow S r := by
  obtain ⟨q,l,rfl⟩ := h
  have b := v.bounded _ l
  have k := legal b (measured v l).2
  exact ⟨_,segment v l b k.1 (ident _ _) k.2 t,by rw [same_line,visible]⟩

def forward (v : Good S r) : C(↥(tube S r),↥(shadow S r)) :=
  ⟨fun x => ⟨decode r x.val,read v x.property⟩,
    ((c_decode _).comp continuous_subtype_val).subtype_mk _⟩
def back (v : Good S r) : C(↥(shadow S r),↥(tube S r)) :=
  ⟨fun x => ⟨x.val,subset v x.property⟩,continuous_subtype_val.subtype_mk _⟩

def equivalence (v : Good S r) : ↥(tube S r) ≃ₕ ↥(shadow S r) where
  toFun := forward v
  invFun := back v
  left_inv := (motion (f:=ContinuousMap.id _) (g:=(back v).comp (forward v))
    (fun p t => pull v p.2 t)).symm
  right_inv := (motion (f:=ContinuousMap.id _) (g:=(forward v).comp (back v))
    (fun p t => stay v p.2 t)).symm

theorem intact (v : Good S r) (h : ∀ i, r i<1/2) :
    Nonempty (↥(tube S r) ≃ₕ ↥S) := by
  have e : view r=id := by funext x i;exact ite_eq_left (h i)
  have w : shadow S r=S := by rw [shadow,e,Set.image_id]
  have a : Nonempty (↥(tube S r) ≃ₕ ↥(shadow S r)) := ⟨equivalence v⟩
  rwa [w] at a
end
end KnotRoundTrip.Next.Offset
