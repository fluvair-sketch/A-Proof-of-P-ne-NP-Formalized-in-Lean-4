import PanelSupport

/-! Classification of the full unpunctured cubical fibre, including the actual Boolean relay wires. The remaining free, unused positions of a padded encoding form a separate contractible cube. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

namespace Geo
open unitInterval
open scoped ContinuousMap
variable {L : Layout n m} {H : Sheet n} {e : Test n} {s : Bool}
    {p q : Space n m} {v : Triple} {j : Lane}

theorem forward_backward (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    (ContinuousMap.id _).Homotopic ((backMap L H e s).comp (frontMap L H e s)) := by
  let A := X L H e s
  let f := (backMap L H e s).comp (frontMap L H e s)
  have u : Continuous (fun x : I×A => x.2.val) := continuous_subtype_val.comp continuous_snd
  have v : Continuous (fun x : I×A => (f x.2).val) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_snd)
  exact Flags.sweep (fun x : I×A => blend x.2.val (f x.2).val x.1)
    (blend_c u v continuous_fst)
    (fun x => stays x.2.2 (f x.2).2 (smaller x.2.2) (stationary x.2.2) x.1)
    (fun _ => starts _ _) (fun _ => ends _ _)
theorem backward_forward (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    (ContinuousMap.id _).Homotopic ((frontMap L H e s).comp (backMap L H e s)) := by
  let A := D (H e && s)
  let f := (frontMap L H e s).comp (backMap L H e s)
  have path : Continuous (fun x : I×A => segment x.2.val (f x.2).val x.1) := by
    apply continuous_pi
    intro i
    have t : Continuous (fun z : I×A => z.1.val) := continuous_subtype_val.comp continuous_fst
    have a : Continuous (fun z : I×A => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have b : Continuous (fun z : I×A => (f z.2).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    exact ((continuous_const.sub t).mul a).add (t.mul b)
  refine Flags.sweep _ path
    (fun x => connects x.2.2 (f x.2).2 (fun t => ?_) x.1) ?_ ?_
  · obtain ⟨i,g⟩ := x.2.2.2.2 t
    exact ⟨i,g,preserves x.2 i g⟩
  · intro w;funext i;exact mix_left _ _
  · intro w;funext i;exact mix_right _ _

def equivalence (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    X L H e s ≃ₕ D (H e && s) where
  toFun := frontMap L H e s
  invFun := backMap L H e s
  left_inv := (forward_backward L H e s).symm
  right_inv := (backward_forward L H e s).symm

theorem classify (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    ContractibleSpace (X L H e s) ↔ (H e && s)=false :=
  (equivalence _ _ _ _).contractibleSpace_iff.trans (shape _)
theorem loop (h : H e=true) (L : Layout n m) :
    Nonempty (X L H e true ≃ₕ Apex.Ring) := by
  have a := equivalence L H e true
  rw [h] at a
  exact ⟨a.trans circle.toHomotopyEquiv⟩
theorem detect_iff (L : Layout n m) (H : Sheet n) (e : Test n) :
    signal L H e=true ↔ ¬Nonempty (X L H e false ≃ₕ X L H e true) := by
  rw [exact_signal]
  constructor
  · rintro a ⟨g⟩
    have k := g.contractibleSpace_iff
    rw [classify,classify,a] at k
    simp at k
  intro h
  by_contra g
  have a := equivalence L H e true
  have b := equivalence L H e false
  rw [Bool.eq_false_iff.mpr g] at a b
  exact h ⟨b.trans a.symm⟩
theorem count_iff (L : Layout n m) (H : Sheet n) (e : Test n) (s : Bool) :
    charge L H e s=20 ↔ ContractibleSpace (X L H e s) := by
  rw [classify,amount]
  cases H e <;> cases s <;> decide

end Geo

end
end KnotRoundTrip.Next.Shore.Panel
