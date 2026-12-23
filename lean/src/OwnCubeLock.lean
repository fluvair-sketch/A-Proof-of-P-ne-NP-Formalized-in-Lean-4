import OwnCubePair

/-! Place the unique sign change at any specified dependency.
Complementing every sign together preserves its position and lets
us fix which actual failed row labels that dependency. Both chosen
program outputs are compared on *all* native checks. -/
namespace CoastlineQ.Own.Cube
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y c w : W} {T : Finset W} {S : List W} {a d : W → W}

namespace Orient
variable {n : ℕ} (u : Feedback.Native.Ring n a d) (g : Fin n → Bool)

theorem complement (j : ℕ) : signAt u (fun i => !(g i)) j= !(signAt u g j) := by
  unfold signAt
  exact (by decide : ∀ p q : Bool, (p ^^ (!q))= !(p ^^ q)) _ _

theorem invariant (j : ℕ) : fault u (fun i => !(g i)) j ↔ fault u g j := by
  rw [fault,fault,complement,complement]
  cases signAt u g j <;> cases signAt u g (j+1) <;> decide

theorem reversed_check (i : Fin u.n) :
    check u (fun k => !(g k)) i false=check u g i true := by
  simp only [check,destination,complement]
  cases signAt u g (i.val+1) <;> rfl

end Orient

open Orient

structure Locked (p : W) (x y : W) (a d : W → W)
    (u : Feedback.Native.Ring (Shore.width p) a d)
    (g : Fin (Shore.width p) → Bool) (i : Fin u.n) : Prop where
  only : ∀ j<u.n, fault u g j ↔ j=i.val
  first : check u g i false=x
  second : check u g i true=y
  left : d (code u g i true)=x
  right : d (code u g i false)=y
  lbad : Fault p (code u g i true) x
  rbad : Fault p (code u g i false) y

variable (u : Feedback.Native.Ring (Shore.width p) a d)
  (g : Fin (Shore.width p) → Bool) (i : Fin u.n)

theorem PairFace.align (f : PairFace p T x y S) (good : Strong p S a d) :
    ∃ g : Fin (Shore.width p) → Bool,
      (∀ j<u.n, fault u g j ↔ j=i.val) ∧ check u g i false=x := by
  obtain ⟨s,step⟩ := place_one u i.val i.isLt
  have two (z : Bool) : check u s i z=x ∨ check u s i z=y :=
    f.dichotomy (Orient.actual u s i good z).1 (Orient.actual u s i good z).2
  rcases two false with l|r
  · exact ⟨s,step,l⟩
  exact ⟨fun k => !(s k),fun j h => (invariant u s j).trans (step j h),
    (reversed_check u s i).trans ((two true).resolve_right fun e =>
      different u s i (e.trans r.symm))⟩

theorem PairFace.lock (f : PairFace p T x y S) (good : Strong p S a d) :
    ∃ g : Fin (Shore.width p) → Bool, Locked p x y a d u g i := by
  obtain ⟨s,place,left⟩ := f.align u i good
  have other := Orient.actual u s i good true
  have right := (f.dichotomy other.1 other.2).resolve_left
    (fun eq => different u s i (eq.trans left.symm))
  have bad : fault u s i := (place _ i.isLt).mpr rfl
  have eq := ((switch u s i).mpr bad).trans left
  have ne : d (code u s i false) ≠ x := fun e =>
    (reverse_switch u s i).mp (e.trans left.symm) bad
  have rb : d (code u s i false) = y :=
    (f.range good (nbits (source u s i false))).2.1.resolve_left ne
  have first := (Orient.pair u s i good true).2
  have second := (Orient.pair u s i good false).2
  rw [eq] at first
  rw [rb] at second
  exact ⟨s,place,left,right,eq,rb,first,second⟩

theorem Locked.all_rows (h : Locked p x y a d u g i) (valid : p∈Shore.dom)
    (cx : Fault p c x) (cy : Fault p w y) :
    (∀ v, demand p (code u g i true) v ↔ demand p c v) ∧
    (∀ v, demand p (code u g i false) v ↔ demand p w v) :=
  ⟨h.lbad.same cx valid,h.rbad.same cy valid⟩

theorem Locked.incompatible (h : Locked p x y a d u g i) (valid : p∈Shore.dom) :
    x≠y ∧ code u g i true≠code u g i false ∧
    ¬demand p (code u g i true) x ∧ demand p (code u g i true) y ∧
    demand p (code u g i false) x ∧ ¬demand p (code u g i false) y := by
  have ne : x≠y := fun e => different u g i (h.second.trans (e.symm.trans h.first.symm))
  rw [h.lbad.pass valid,h.lbad.pass valid,h.rbad.pass valid,h.rbad.pass valid]
  exact ⟨ne,fun e => ne (h.left.symm.trans ((congrArg d e).trans h.right)),
    not_not.mpr rfl,Ne.symm ne,ne,not_not.mpr rfl⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.PairFace.lock
#print axioms CoastlineQ.Own.Cube.Locked.all_rows
#print axioms CoastlineQ.Own.Cube.Locked.incompatible
