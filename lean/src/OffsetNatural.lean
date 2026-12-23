import OffsetClip

/-! Compatibility with enlargement. The horizontal arrows are actual
inclusions, not just some homotopy equivalences. Passage between
different thresholds is modeled by ordinary coordinate projection. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

theorem grows (e : r≤s) : tube S r ⊆ tube S s := by
  rintro p ⟨u,q,b,h⟩
  exact ⟨u,q,b,fun i => (h i).trans (e i)⟩
theorem compose (e : r≤s) (p : Space) : view s (view r p)=view s p := by
  funext i
  rw [view,view,view]
  by_cases v : s i<1/2
  · rw [ite_eq_left v,ite_eq_left v,ite_eq_left ((e i).trans_lt v)]
  rw [ite_eq_right v,ite_eq_right v]
theorem projects (e : r≤s) (h : p∈shadow S r) : view s p∈shadow S s := by
  obtain ⟨q,t,rfl⟩ := h
  exact ⟨q,t,(compose e _).symm⟩
def incl (S : Set Space) (e : r≤s) : C(↥(tube S r),↥(tube S s)) :=
  ⟨fun p => ⟨p.val,grows e p.2⟩,continuous_subtype_val.subtype_mk _⟩
def forget (S : Set Space) (e : r≤s) : C(↥(shadow S r),↥(shadow S s)) :=
  ⟨fun p => ⟨view s p.val,projects e p.2⟩,
    ((c_view _).comp continuous_subtype_val).subtype_mk _⟩
theorem compatible (v : Good S r) (w : Good S s) (e : r≤s) (h : p∈tube S r) (t : I) :
    line (decode s p) (view s (decode r p)) t∈shadow S s := by
  obtain ⟨_,q,j,u⟩ := h
  have a := legal (v.bounded _ j) u
  have m : near s p q := fun i => (u i).trans (e i)
  have c := legal (w.bounded _ j) m
  have b : respects s q (fit r p q) :=
    ⟨a.2.1,fun i l => a.2.2 _ (le_antisymm ((e i).trans_eq l) (v.positive _))⟩
  refine ⟨_,segment w j c.1 a.1 c.2 b t,?_⟩
  rw [same_line,visible,←compose e (fit r p q),visible]

theorem square (v : Good S r) (w : Good S s) (e : r≤s) :
    ((forward w).comp (incl S e)).Homotopic ((forget S e).comp (forward v)) :=
  motion (fun p t => compatible v w e p.2 t)

def same (r s : Space) := ∀ i, r i<1/2 ↔ s i<1/2
theorem fixed (h : same r s) : view r=view s := by
  funext p i;unfold view
  by_cases t : r i<1/2
  · rw [ite_eq_left t,ite_eq_left ((h i).mp t)]
  rw [ite_eq_right t,ite_eq_right (mt (h i).mpr t)]
theorem retract (v : Good S r) (w : Good S s) (h : same r s) (p0 : p∈tube S s) :
    decode s p∈tube S r := by
  have e : shadow S r=shadow S s := by rw [shadow,shadow,fixed h]
  exact subset v (e.symm ▸ read w p0)
theorem joint (v : Good S r) (w : Good S s) (e : r≤s) (h : same r s) (p0 : p∈tube S r)
    (t : I) : line p (decode s p) t∈tube S r := by
  obtain ⟨u,q,l,m⟩ := p0
  have j : near s p q := fun i => (m i).trans (e i)
  have k := legal (w.bounded _ l) j
  have a := measured v (old_face w l j)
  rw [fixed h,visible] at a
  exact ⟨(along u a.1 t).1,_,segment w l (w.bounded _ l) k.1 (ident _ _) k.2 t,combine m a.2 t⟩

def reverse (v : Good S r) (w : Good S s) (h : same r s) : C(↥(tube S s),↥(tube S r)) :=
  ⟨fun p => ⟨_,retract v w h p.2⟩,((c_decode _).comp continuous_subtype_val).subtype_mk _⟩
def unchanged (v : Good S r) (w : Good S s) (e : r≤s) (h : same r s) :
    ↥(tube S r) ≃ₕ ↥(tube S s) where
  toFun := incl S e
  invFun := reverse v w h
  left_inv := (motion (f:=ContinuousMap.id _) (g:=(reverse v w h).comp (incl S e))
    (fun p t => joint v w e h p.2 t)).symm
  right_inv := (motion (f:=ContinuousMap.id _) (g:=(incl S e).comp (reverse v w h))
    (fun p t => pull w p.2 t)).symm

def centre : Space := fun _ => 1/2
theorem star (v : Good S r) (p0 : p∈tube S r) (h : ∀ i, 1/2≤r i) (t : I) :
    line p centre t∈tube S r := by
  have e : decode r p=centre := funext fun i => ite_eq_right (not_lt_of_ge (h i))
  rw [←e]
  exact pull v p0 t
theorem filled (v : Good S r) (u : S.Nonempty) (h : ∀ i, 1/2≤r i) :
    ContractibleSpace ↥(tube S r) := by
  let p := u.choose
  have t := included v u.choose_spec
  have c : centre∈tube S r := by
    simpa only [_root_.Path.target] using star v t h 1
  let a : ↥(tube S r) := ⟨_,c⟩
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨a,motion (fun x t => star v x.2 h t)⟩
end
end KnotRoundTrip.Next.Offset
