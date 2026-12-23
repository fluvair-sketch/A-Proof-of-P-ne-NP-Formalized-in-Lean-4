import LatticeOriginal
import CrossingRow

/-! At the midpoint of a live subcube, any one actual checker row can be made word-for-word identical for all future raw circuits by pinning at most two more digits. The midpoint itself need not belong to the resulting face. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

open Coast.Native (invariantOfCode testTrialBits nativeTrialDecodeState)
variable {X Y : Face m}
def answer (M : TM j) (u : Digits m) (r : Word) (C : RawCircuit) :=
  Shore.rawTest (packet M u) C.encode r
def stable (M : TM j) (X : Face m) (r : Word) :=
  ∀ v, live X v → ∀ u, live X u → ∀ C, answer M v r C=answer M u r C
def enforce (M : TM j) (X : Face m) (r : Word) (C : RawCircuit) :=
  ∀ u, live X u → answer M u r C=[true]

theorem same_row (b : large M m) (u : Digits m) (r : Word) (C : RawCircuit) :
    answer M u r C = [testTrialBits (machine M).toTM (cfg M u)
      (2^(2*length M m+2)) (2*length M m+3) (nativeTrialDecodeState (machine M))
      (invariantOfCode (k:=2) (machine M) (2*length M m+3) C) r] := by
  rw [answer,←actual b,Shore.worker,clock b,deadline b]
  rfl

theorem frozen (b : large M m) (p : Midpoint X u) (r : Word) :
    ∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+2 ∧ stable M Y r ∧
      ∀ v, live Y v → ∀ C, answer M v r C=answer M u r C := by
  obtain ⟨Y,q,g,k⟩ := group (D:=machine M) (C:=cfg M) (header b) (values b)
    (lookup M m) p (2^(2*length M m+2)) (2*length M m+3)
    (nativeTrialDecodeState (machine M)) r
  have eq (v) (d : live Y v) (C : RawCircuit) : answer M v r C=answer M u r C := by
    rw [same_row b,same_row b,k _ d]
  exact ⟨Y,q,g,fun v d w e C => (eq v d C).trans (eq w e C).symm,eq⟩
theorem shrink (v : within Y X) (g : stable M X r) : stable M Y r :=
  fun _ a _ b => g _ (v _ a) _ (v _ b)
theorem transmit (g : stable M X r) (v : live X u) {C : RawCircuit}
    (h : answer M u r C=[true]) : enforce M X r C :=
  fun _ a => (g _ a _ v _).trans h

def strong (M : TM j) (m : ℕ) :=
  large M m ∧ 1024≤length M m ∧ ∀ u : Digits m, Shore.real M (arg M u)

theorem abundant (h : fast M) :
    ∃ L, ∀ m≥L, strong M m := by
  obtain ⟨_,T,r,s⟩ := h
  obtain ⟨H,a⟩ := Shore.cofinal r s
  refine ⟨H+(Cylinder.desc M).length+1024,fun m l => ?_⟩
  have z : H+(Cylinder.desc M).length≤2^m :=
    (show _≤m by omega).trans (Nat.lt_two_pow_self.le)
  refine ⟨(show (Cylinder.desc M).length≤2^m by omega),by unfold length;omega,fun u => ?_⟩
  exact (a (arg M u) (Nat.le_sub_of_add_le (z.trans (enough u)))).1

theorem domain (g : strong M m) (u : Digits m) : packet M u∈Shore.dom := by
  rw [←actual g.1];exact PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own ..
theorem forbidden (g : strong M m) (u : Digits m) : packet M u∉Shore.Q := by
  rw [←actual g.1];exact Shore.no (g.2.2 u)
theorem row_width (g : strong M m) (u : Digits m) :
    Shore.width (packet M u)=14*length M m+33 := by
  rw [Crossing.dim (domain g u),len];unfold Coast.Native.trialBitLength;omega

theorem fit (g : strong M m) (u : Digits m) (S : Finset Word)
    (l : S.card≤Coast.Native.limit (length M m)) :
    ∃ C : RawCircuit, C.encode.length≤(length M m)^3 ∧ ∀ r∈S, answer M u r C=[true] := by
  have h : (Shore.page M (arg M u)).length=length M m := (congrArg List.length (actual g.1 u)).trans (len ..)
  have t := Shore.one_sided (g.2.2 u) (g.2.1.trans_eq h.symm) S (l.trans_eq (congrArg Coast.Native.limit h.symm))
  rw [actual g.1,len] at t
  exact t

end Cube

end
end KnotRoundTrip.Next.OwnerRows
