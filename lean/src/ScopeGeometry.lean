import ScopeFast
import FibreCube

/-! All physical vertices, including the optional probes, are retained. Over any prescribed subset of the old-coordinate space, projection and the zero section give a homotopy equivalence. The deformation is simultaneous in all odd coordinates. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

namespace Geo
open Chambers.Geo (Space corner cube unit pick round line along)
open Shore.Apex.Single.Fibre.Top (answers short short_c finite extend)
open scoped ContinuousMap
open unitInterval
variable {p q : Space} {U : Set Space}

def read (p : Space) : Space := fun i => p (2*i)
def zero (p : Space) : Space := fun i => if i%2=0 then p (i/2) else 0
theorem reset (p : Space) : read (zero p)=p := by funext i;simp [read,zero]
theorem unset (p : Space) (t : Probe n) : zero p (site t)=0 :=
  ite_eq_right (by unfold site;omega)
theorem read_c : Continuous read := continuous_pi fun _ => continuous_apply _
theorem zero_c : Continuous zero := by
  apply continuous_pi
  intro i
  unfold zero
  split_ifs
  · exact continuous_apply _
  exact continuous_const

def choose (p : Space) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i%2=0 then a (i/2) else decide (p i≠0)
theorem saved (p : Space) (a : TotalAssignment) : old (choose p a)=a := by
  funext i;simp [old,choose]
theorem extra (p : Space) (a : TotalAssignment) (t : Probe n) :
    choose p a (site t)=decide (p (site t)≠0) := ite_eq_right (by unfold site;omega)
theorem chosen (h : corner (read p) a) : corner p (choose p a) := by
  intro i
  by_cases f : i%2=0
  · have t : read p (i/2)=p i := congrArg p (show 2*(i/2)=i by omega)
    rw [choose,ite_eq_left f,←t]
    exact h _
  rw [choose,ite_eq_right f]
  constructor <;> intro f <;> simp [f]

theorem old_corner (h : corner p a) : corner (read p) (old a) := fun i => h (2*i)
theorem projects (x : p∈answers (raw n φ)) : read p∈answers φ := by
  refine ⟨fun i => x.1 _,fun a t => ?_⟩
  have v := ((actual _ _ _).mp (x.2 _ (chosen t))).1
  rwa [saved] at v
theorem section_ok (x : p∈answers φ) (n : ℕ) : zero p∈answers (raw n φ) := by
  refine ⟨?_,fun a k => (actual _ _ _).mpr ?_⟩
  · intro i
    unfold zero;split
    · exact x.1 _
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨x.2 _ (by simpa only [reset] using old_corner k),?_⟩
  exact fun t h => (Bool.false_ne_true (((k _).1 (unset _ t)).symm.trans h)).elim

theorem along_data (x : p∈answers (raw n φ)) (r : I) :
    line p (zero (read p)) r∈answers (raw n φ) ∧ read (line p (zero (read p)) r)=read p := by
  obtain ⟨h,t⟩ := along x.1 (section_ok (projects x) n).1 r
  have E : read (line p (zero (read p)) r)=read p :=
    funext fun i => t (2*i) (congrFun (reset (read p)) i).symm
  refine ⟨⟨h,fun a b => (actual _ _ _).mpr ?_⟩,E⟩
  have c : corner (read p) (old a) := E ▸ old_corner b
  have G := (actual _ _ _).mp (x.2 _ (chosen c))
  rw [saved] at G
  refine ⟨G.1,fun i k => ?_⟩
  have y : p (site i)≠0 := by
    intro e
    have v := (t (site i) (e.trans (unset _ _).symm)).trans e
    exact Bool.false_ne_true (((b _).1 v).symm.trans k)
  have w := G.2 i ((extra p (old a) i).trans (decide_eq_true y))
  rwa [saved] at w

def low (φ : CNF) (U : Set Space) := {p | p∈answers φ ∧ p∈U}
def high (n : ℕ) (φ : CNF) (U : Set Space) := low (raw n φ) (read ⁻¹' U)
def drop (n : ℕ) (φ : CNF) (U : Set Space) : C(↥(high n φ U),↥(low φ U)) :=
  ⟨fun x => ⟨_,projects x.2.1,x.2.2⟩,(read_c.comp continuous_subtype_val).subtype_mk _⟩
def add (n : ℕ) (φ : CNF) (U : Set Space) : C(↥(low φ U),↥(high n φ U)) :=
  ⟨fun y => ⟨_,section_ok y.2.1 _,show read (zero y.val)∈U by rw [reset];exact y.2.2⟩,
    (zero_c.comp continuous_subtype_val).subtype_mk _⟩
def retract (n : ℕ) (φ : CNF) (U : Set Space) : ↥(high n φ U) ≃ₕ ↥(low φ U) where
  toFun := drop n φ U
  invFun := add n φ U
  left_inv := by
    symm
    have a : Continuous (fun x : I × ↥(high n φ U) => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    refine Flags.sweep (fun x => line x.2.val (zero (read x.2.val)) x.1)
      (Flags.line_c a (zero_c.comp (read_c.comp a)) continuous_fst)
      (fun x => ?_) (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
    obtain ⟨k,e⟩ := along_data x.2.2.1 x.1
    exact ⟨k,show read _∈U from e.symm ▸ (show read x.2.val∈U from x.2.2.2)⟩
  right_inv := by
    have e : (drop n φ U).comp (add n φ U)=ContinuousMap.id _ :=
      ContinuousMap.ext fun p => Subtype.ext (reset p.val)
    rw [e]

end Geo

end
end KnotRoundTrip.Next.Scope
