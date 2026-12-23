import FourthLink
import FourthDegree

/-! The same parametrized triangle boundary lies in both surfaces. An extension takes the prescribed nonzero discriminant on that boundary and can be arbitrary elsewhere. The map is supplied by the prover and can use all the geometry. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Apex (Point)
open unitInterval
open scoped ContinuousMap
variable {S : Set Point} {r : ℤ}
def rim (z : Apex.Ring) : Point := Apex.embed (Apex.mark z).val
theorem rim_c : Continuous rim :=
  continuous_subtype_val.comp (Apex.reverse.continuous.comp Apex.radial.symm.continuous)
theorem contained (b s : Bool) (z : Apex.Ring) : rim z∈Apex.link b s := by
  have h : rim z∈Apex.link true true := Apex.to_link _
  refine ⟨h.1,h.2.1,?_⟩
  have u := h.2.2
  simp only [Apex.support,Apex.actual,Apex.face] at u ⊢
  exact ⟨u.1,u.2.1,fun a c _ _ => u.2.2 a c trivial trivial⟩

def extendsOver (S : Set Point) (r : ℤ) :=
  ∃ (inside : ∀ z, rim z∈S) (f : C(↥S,ℂ)), (∀ p, f p≠0) ∧
    ∀ z : Apex.Ring, f ⟨rim z,inside z⟩ = z.val^r
theorem trivial (u : ∀ z, rim z∈S) : extendsOver S 0 :=
  ⟨u,ContinuousMap.const _ 1,fun _ => one_ne_zero,fun _ => (zpow_zero _).symm⟩

def direction : C(Apex.Strict,Apex.Ring) :=
  ⟨fun p => Apex.cast (Apex.forward p),Apex.radial.continuous.comp Apex.forward.continuous⟩
theorem axis (z : Apex.Ring) : direction ⟨rim z,contained true true z⟩=z := by
  have w : Apex.forward ⟨rim z,contained true true z⟩=Apex.mark z :=
    Subtype.ext (Apex.land _)
  exact (congrArg Apex.cast w).trans (Apex.mark_first z)
theorem strict (r : ℤ) : extendsOver (Apex.link true true) r := by
  let f : C(Apex.Strict,ℂ) := ⟨fun p => (direction p).val^r,
    (continuous_subtype_val.comp direction.continuous).zpow₀ r
      (fun p => .inl (Apex.circle_ne _))⟩
  exact ⟨contained _ _,f,fun p => zpow_ne_zero _ (Apex.circle_ne _),
    fun z => congrArg (fun y : Apex.Ring => y.val^r) (axis z)⟩
theorem constant_degree (a : ContractibleSpace ↥S) (g : extendsOver S r) : r=0 := by
  obtain ⟨v,f,no,b⟩ := g
  obtain ⟨p,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp a
  let u : I → ↥S := fun t => ⟨rim (Apex.path t),v _⟩
  have c : Continuous u := (rim_c.comp Apex.path_c).subtype_mk _
  let Q : I×I → ℂ := fun w => f (H (w.1,u w.2))
  have h : Continuous Q := f.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (c.comp continuous_snd)))
  refine fixed_degree Q h (fun _ => no _) ?_ ?_ ?_
  · intro t
    have e : u 0=u 1 := Subtype.ext (congrArg rim Apex.lap)
    change f (H (t,u 0))=f (H (t,u 1));rw [e]
  · exact fun t => (congrArg f (H.map_zero_left (u t))).trans (b _)
  intro t
  have e (i : I) : Q (1,i)=f p := congrArg f (H.map_one_left _)
  exact (e t).trans (e _).symm

theorem classification (b s : Bool) (r : ℤ) :
    extendsOver (Apex.link b s) r ↔ r=0 ∨ (b=true ∧ s=true) := by
  constructor
  · intro k
    by_cases d : b=true ∧ s=true
    · exact .inr d
    exact .inl (constant_degree ((Apex.classify _ _).mpr d) k)
  rintro (rfl|⟨rfl,rfl⟩)
  · exact trivial (contained b s)
  exact strict r

end
end KnotRoundTrip.Next.Fourth
