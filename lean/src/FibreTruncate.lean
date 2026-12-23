import FibreModel

/-! The nonprinted tail is a free contractible factor. The
identity on the finite prefix is kept throughout the deformation. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start challenge)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

theorem preserve (h : ok z d u) (m : ∀ i<size z, a i=u i) : ok z d a := by
  obtain ⟨f,v,y⟩ := h
  have l := top_width z
  have t (i : ℕ) (k : i≤8) : data z a i=data z u i :=
    m _ (show i+1+Overall.N z<Chambers.width (formula z) by omega)
  refine ⟨Eq.trans ?_ f,(m _ (show Overall.N z<Chambers.width (formula z) by omega)).trans v,?_⟩
  · apply CNF.evalTotal_eq_of_agree_internal
    intro c g l k
    exact m _ (Nat.lt_succ_of_le (((Clause.var_le_maxVar k).trans
      (CNF.clause_maxVar_le_maxVar g)).trans (CNF.maxVar_le_encode_length _)))
  rw [Gate.marks,t 7 (by decide),t 8 (by decide),t 3 (by decide),
    t 0 (by decide),t 1 (by decide),t 4 (by decide)]
  exact y

theorem stretch (h : p∈full z d) (t : I) :
    line p (shorten z p) t∈full z d := by
  obtain ⟨q,e⟩ := along h.1 (short h).1.1 t
  refine ⟨q,fun a k => ?_⟩
  let u := fun i => if i<size z then a i else pick p i
  have g : corner p u := by
    intro i
    by_cases l : i<size z
    · have b := e _ (show p i=shorten z p i from (ite_eq_left l).symm)
      rw [show u i=a i from ite_eq_left l,←b]
      exact k i
    simpa only [u,ite_eq_right l] using round p i
  exact preserve (h.2 _ g) (fun i l => (ite_eq_left l).symm)

def take (z : Bits) (d : Slot) : C(↥(full z d),↥(region z d)) :=
  ⟨fun p => ⟨_,short p.2⟩,((shorten_c z).comp continuous_subtype_val).subtype_mk _⟩
def place (z : Bits) (d : Slot) : C(↥(region z d),↥(full z d)) :=
  ⟨fun p => ⟨_,inside_region p.2⟩,continuous_subtype_val.subtype_mk _⟩
def ordinary (z : Bits) (d : Slot) : ↥(full z d) ≃ₕ ↥(region z d) where
  toFun := take z d
  invFun := place z d
  left_inv := by
    symm
    have v : Continuous (fun t : I × ↥(full z d) => t.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact Flags.sweep (fun t => line t.2.val (shorten z t.2.val) t.1)
      (Flags.line_c v ((shorten_c _).comp v) continuous_fst)
      (fun u => stretch u.2.2 u.1) (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
  right_inv := by
    have e : (take z d).comp (place z d)=ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (compact p.2)
    rw [e]

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
