import PickFaces

/-! A strong deformation retraction inside the actual time field.
The projection is entrywise, with a continuous coordinate insertion
as right inverse. The proof never assigns heights to crossings. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

theorem view_c (n : ℕ) : Continuous (view (0:ℝ) n) := by
  apply continuous_pi
  intro i
  by_cases h : i<n+1
  · simp only [view,ite_eq_left h]; exact continuous_apply _
  simp only [view,ite_eq_right h]; exact continuous_const
theorem inject_c (n : ℕ) : Continuous (inject (0:ℝ) n) := by
  apply continuous_pi
  intro i
  by_cases h : 0 < i ∧ i≤n+1
  · simp only [inject,ite_eq_left h]; exact continuous_apply _
  simp only [inject,ite_eq_right h]; exact continuous_const

abbrev Times (n : ℕ) (s c : Bits) := ↥(badClock n s c)
def takeAway (e : shell φ.encode.length s) (h : φ.Is3CNF) :
    C(Times φ.encode.length s (candidate φ.encode),↥(cube φ)) :=
  ⟨fun p => ⟨_, from_clock e h p.2⟩, ((view_c _).comp continuous_subtype_val).subtype_mk _⟩
def putBack (e : shell φ.encode.length s) (h : φ.Is3CNF) :
    C(↥(cube φ),Times φ.encode.length s (candidate φ.encode)) :=
  ⟨fun p => ⟨_,to_clock e h p.2⟩, ((inject_c _).comp continuous_subtype_val).subtype_mk _⟩

def geometry (e : shell φ.encode.length s) (h : φ.Is3CNF) :
    Times φ.encode.length s (candidate φ.encode) ≃ₕ ↥(cube φ) where
  toFun := takeAway e h
  invFun := putBack e h
  left_inv := by
    symm
    let T := Times φ.encode.length s (candidate φ.encode)
    let f := (putBack e h).comp (takeAway e h)
    have v : Continuous (fun x : I×T => (f x.2).val) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    refine Flags.sweep (fun x : I×T => Chambers.Geo.line x.2.val (f x.2).val x.1)
      (Flags.line_c (continuous_subtype_val.comp continuous_snd) v continuous_fst)
      ?_ (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    rintro ⟨t,p⟩
    obtain ⟨u,b⟩ := Chambers.Geo.along p.2.1 (f p).2.1 t
    exact shift e h p.2 u b
  right_inv := by
    have u : (takeAway e h).comp (putBack e h)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      exact fun p => Subtype.ext (back p.2)
    rw [u]

theorem fixed_during (u : p∈cube φ) (t : I) :
    let n := φ.encode.length
    let q := inject (0:ℝ) n p
    Chambers.Geo.line q (inject 0 n (view (0:ℝ) n q)) t=q := by
  dsimp only
  rw [back u]
  funext i
  change (1-(t:ℝ))*_+(t:ℝ)*_ = _
  ring

theorem on_all (n : ℕ) : page n∈Q ∧ (∃ r, shell n r) ∧
    ∀ r, shell n r → ∀ φ : CNF, φ.Is3CNF → φ.encode.length=n →
      fit n (candidate φ.encode) ∧
      (honest n (candidate φ.encode) ↔ ¬φ.Satisfiable) ∧
      Nonempty (Times n r (candidate φ.encode) ≃ₕ ↥(cube φ)) := by
  refine ⟨admits n,frames n,fun r e φ h l => ?_⟩
  subst n
  exact ⟨(handles h).1,(handles h).2.1,⟨geometry e h⟩⟩

end
end KnotRoundTrip.Next.Shore.Pick
