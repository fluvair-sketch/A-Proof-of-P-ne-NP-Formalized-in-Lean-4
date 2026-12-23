import MeshProject

/-! Filling all corners after projection produces the flag complex,
up to the explicit reflection of the first coordinate. In particular
we obtain a homeomorphism for the projected image, stronger than
homotopy equivalence of the unsimplified solution space. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers.Geo (cube Space corner)
open Flags (Graph text formula top)
open scoped ContinuousMap
variable {G : Graph} {w z v : W}

open Chambers.Geo (draw)
variable {s : Space} {a : TotalAssignment}

theorem flag (G : Graph) (s : Space) : s∈Flags.crown G ↔
    Chambers.Geo.unit s ∧ ∀ b, corner s b → draw b∈Flags.crown G := by
  have o (b : TotalAssignment) (t : corner s b) (j) (e : s j=0) : draw b j=0 := by
    simp [draw,(t j).1 e]
  constructor
  · rintro ⟨⟨p,v⟩,i,b,f⟩
    refine ⟨p.1,fun a t => ⟨⟨⟨fun j => ?_,fun j l => o a t j (p.2 j l)⟩,?_⟩,i,b,?_⟩⟩
    · cases h : a j <;> simp [Flags.unit,draw,h]
    · exact fun j l k m h => (v j l k m h).imp (o _ t _) (o _ t _)
    simp [draw,(t i).2 f]
  rintro ⟨u,h⟩
  have p := h _ (Flags.corner_of s (fun _ => True))
  have d (i) (q : draw (Flags.co s (fun _ => True)) i=0) : s i=0 := by
    simpa [draw,Flags.co] using q
  obtain ⟨_,i,l,e⟩ := h _ (Chambers.Geo.round s)
  exact ⟨⟨⟨u,fun i l => d i (p.1.1.2 i l)⟩,
    fun i l j k t => (p.1.2 i l j k t).imp (d i) (d j)⟩,
    i,l,by simpa [draw,Chambers.Geo.pick] using e⟩

theorem mirror_c : Continuous mirror := by
  apply continuous_pi
  intro i
  by_cases e : i=0
  · simp only [mirror,ite_eq_left e];exact continuous_const.sub (continuous_apply i)
  simp only [mirror,ite_eq_right e];exact continuous_apply i

theorem mirror_unit (h : Chambers.Geo.unit s) : Chambers.Geo.unit (mirror s) := by
  intro i
  rw [mirror]
  split
  · exact ⟨sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩
  exact h i
theorem mirror_corner (h : corner s a) : corner (mirror s) (reflected a) := by
  intro i
  rw [mirror,reflected]
  split
  · exact ⟨fun k => by rw [(h i).2 (by linarith)];rfl,fun k => by rw [(h i).1 (by linarith)];rfl⟩
  exact h i

theorem filled (G : Graph) (w : W) (s : Space) :
    s∈project G (board w) ↔ mirror s∈Flags.crown G := by
  rw [flag]
  constructor
  · intro t
    refine ⟨mirror_unit t.1,fun b u => (boolean G w b).mp ?_⟩
    have k := mirror_corner u
    rw [mirror_twice] at k
    obtain ⟨a,v,e⟩ := t.2 _ k
    exact ⟨a,v,by rw [dual,e,reflect_twice]⟩
  rintro ⟨t,f⟩
  have m := mirror_unit t
  rw [mirror_twice] at m
  refine ⟨m,fun b g => ?_⟩
  obtain ⟨a,v,e⟩ := (boolean G w _).mpr (f _ (mirror_corner g))
  rw [dual] at e
  exact ⟨a,v,(reflect_twice _).symm.trans ((congrArg reflected e).trans (reflect_twice _))⟩

def shadow (G : Graph) (w : W) : ↥(project G (board w)) ≃ₜ ↥(Flags.crown G) where
  toFun x := ⟨mirror x.val,(filled _ _ _).mp x.2⟩
  invFun x := ⟨mirror x.val,(filled _ _ _).mpr (by rw [mirror_twice];exact x.2)⟩
  left_inv _ := Subtype.ext (mirror_twice _)
  right_inv _ := Subtype.ext (mirror_twice _)
  continuous_toFun := (mirror_c.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (mirror_c.comp continuous_subtype_val).subtype_mk _

end
end KnotRoundTrip.Next.Subdivision
