import Weave.Sharp
import Weave.AffineWall
import Weave.DegreeSix

/-!
The central theorem uses a single function T : (F₂² × F₂²) → F₂³.
The common face is literally the same four entries of T in the three scans.
No assumptions on the complexity of T, and no field-theoretic axioms.
-/
namespace Weave.Verified

open Weave.OddCube (Filling Odd delta)
open Weave.SharedFaces (V zero vxor)
open Weave.AffineWall
open Weave.Cauchy (scan scan_eq_one_iff_perm)

/-- One read of the normalized kernel on an eight-position input cube. -/
def Check (T : Transform) (f : Filling) (w : Bits) : Prop := scan f (cube T w) = 1

def Contract (T : Transform) (f : Filling) : Prop :=
  Check T f p01 ∧ Check T f p10 ∧ Check T f p11

/-- Do not restrict intermediate computations; impose only the final tests. -/
def Valid (T : Transform) : Prop := ∀ f : Filling, Odd f → Contract T f

theorem check_iff {f : Filling} (hf : Odd f) (T : Transform) (w : Bits) :
    Check T f w ↔ Passes T w :=
  scan_eq_one_iff_perm hf (xs:=cube T w) rfl

theorem contract_iff {f : Filling} (hf : Odd f) (T : Transform) :
    Contract T f ↔ Three T := by
  unfold Contract Three
  simp only [check_iff hf]

/-- Existential or universal choice among odd fillings gives exactly the same
set of accepted reports. In particular, fixing f is not a hidden restriction. -/
theorem choice_robust (T : Transform) : (∃ f, Odd f ∧ Contract T f) ↔ Valid T := by
  constructor
  · rintro ⟨f, h, hc⟩ g hg
    exact (contract_iff hg T).mpr ((contract_iff h T).mp hc)
  · exact fun h => ⟨delta, rfl, h delta rfl⟩

theorem detects {T : Transform} {f : Filling} (hf : Odd f) (hc : Contract T f) :
    (S T, R T) ≠ (zero,zero) := three_forces ((contract_iff hf T).mp hc)

private def atColumn (a : Sharp.Face) : Bits → V
  | (false,false) => a.1
  | (false,true) => a.2.1
  | (true,false) => a.2.2.1
  | (true,true) => a.2.2.2

def toReport (d : Sharp.Diagram) : Transform
  | ((false,false), z) => atColumn d.common z
  | ((false,true), z) => atColumn d.arm1 z
  | ((true,false), z) => atColumn d.arm2 z
  | ((true,true), z) => atColumn d.arm3 z

theorem full_spectrum (s r : V) :
    (∃ T : Transform, (S T, R T) = (s,r) ∧ Valid T) ↔ (s,r) ≠ (zero,zero) := by
  constructor
  · rintro ⟨T,hout,h⟩
    rw [← hout]
    exact detects (T:=T) (f:=delta) rfl (h delta rfl)
  · intro h
    obtain ⟨d,hd,ha⟩ := (Sharp.exact_range s r).mpr h
    exact ⟨toReport d,hd,ha⟩

/-- Every pair has an affine witness. Requiring all three rules out all affine
reports. The nonlinear OR report still passes every legal test. -/
theorem affine_boundary :
    (AffinePair p01 p10 ∧ AffinePair p01 p11 ∧ AffinePair p10 p11) ∧
    (∀ T f, Odd f → Contract T f → ¬ IsAffine T) ∧ Valid orMap := by
  refine ⟨affine_pairs, ?_, ?_⟩
  · exact fun T f hf hc => no_affine_three ((contract_iff hf T).mp hc)
  · exact fun f hf => (contract_iff hf orMap).mpr or_three

def plus (u v : V × V) : V × V := (vxor u.1 v.1, vxor u.2 v.2)

/-- No single preselected linear bit can be one on all valid reports. -/
theorem no_single_parity (p : V × V → Bool)
    (linear : ∀ u v, p (plus u v) = Bool.xor (p u) (p v)) :
    ¬ (∀ T, Valid T → p (S T,R T) = true) := by
  intro h
  have hp (u v : V) (hne : (u,v) ≠ (zero,zero)) : p (u,v) = true := by
    obtain ⟨T, he, ht⟩ := (full_spectrum u v).mpr hne
    rw [← he]
    exact h T ht
  let a : V := (true,false,false)
  have e : p (a,a) = Bool.xor (p (a,zero)) (p (zero,a)) := linear (a,zero) (zero,a)
  have e₁ := hp a zero (by unfold a zero; decide)
  have e₂ := hp zero a (by unfold a zero; decide)
  have e₃ := hp a a (by unfold a zero; decide)
  rw [e₁,e₂,e₃] at e
  cases e

/-- A detector defined on the six output bits alone, rejecting zero and
accepting the output of every valid table, has full ANF degree. -/
theorem detector_degree (p : V × V → Bool) (rejects : p (zero,zero) = false)
    (detectsAll : ∀ T, Valid T → p (S T,R T) = true) : DegreeSix.degree p = 6 := by
  apply DegreeSix.exact_degree p rejects
  rintro ⟨s,r⟩ h
  obtain ⟨T, heq, good⟩ := (full_spectrum s r).mpr h
  rw [← heq]
  exact detectsAll T good

theorem detector_attained :
    DegreeSix.degree DegreeSix.nonzero = 6 ∧ DegreeSix.nonzero (zero,zero) = false ∧
    ∀ T, Valid T → DegreeSix.nonzero (S T,R T) = true := by
  refine ⟨DegreeSix.nonzero_degree, rfl, ?_⟩
  intro T h
  have hn := detects (T:=T) (f:=delta) rfl (h delta rfl)
  simp [DegreeSix.nonzero, hn]

end Weave.Verified
