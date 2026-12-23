import StaticBoard
import StaticFP

/-! One fixed 3-SAT root. On the nominated rows the kernel detects the
UNSAT of the selected subcube. The alternative rows work for every a. -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open Pinned (easy switch alternate)
open Weave.OddCube (Corner origin add)
open PanelFormula (candidate)
open TapeCuts (possible)
open scoped Classical
noncomputable section

def value (q : Query) (a : W) := total K15Code.f (truthRow q (main a))
def positive (q : Query) (a : W) := Board.diagonal q (main a) (fun _ => easy++a)

private theorem eq_zero (i j : Slot 7) :
    add (e.symm i) (e.symm j) = origin ↔ j=i :=
  ((by decide : ∀ a b : Corner, add a b = origin ↔ b=a) (e.symm i) (e.symm j)).trans
    e.symm.injective.eq_iff

theorem always (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length) :
    positive (root φ a.length) a := by
  intro i
  refine ⟨diagonal φ a small,?_⟩
  change (candidate (add (e.symm i) (e.symm i)) ++ a) <+: easy ++ a
  rw [(eq_zero i i).mpr rfl]
  exact List.prefix_rfl

theorem backup (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length)
    (even : a.length%2=0) : Square 2 (root φ a.length) (other a) := by
  have g := geometry second φ a even
  exact ⟨fun i => ⟨g.1 i,fun j => (live_alt φ a small _).trans (eq_zero i j)⟩,g.2⟩

theorem selected (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length)
    (even : a.length%2=0) : Square 2 (root φ a.length) (main a) ↔ ¬possible φ a := by
  constructor
  · intro sq sat
    have ok : yes (cell (root φ a.length) (main a) (e origin) (e switch)) := by
      simp only [cell,main,rows,Pinned.make,Equiv.symm_apply_apply]
      exact reopened φ a small sat
    have e' := e.injective (((sq.1 (e origin)).2 (e switch)).mp ok)
    exact (by decide : switch ≠ origin) e'
  · intro no
    have g := geometry first φ a even
    refine ⟨fun i => ⟨g.1 i,fun j => ?_⟩,g.2⟩
    apply (live_main φ a small (add (e.symm i) (e.symm j))).trans
    rw [or_iff_left (fun h => no h.2),eq_zero]

theorem signal (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length)
    (even : a.length%2=0) :
    value (root φ a.length) a = if possible φ a then 0 else 1 := by
  unfold value
  by_cases sat : possible φ a
  · rw [ite_eq_left sat]
    let G := fun i j : Corner => decide (add i j = origin ∨ add i j = switch)
    have eq : truthRow (root φ a.length) (main a) = G := by
      funext i j
      simp only [truthRow,cell,main,rows,Pinned.make,Equiv.symm_apply_apply]
      apply decide_eq_decide.mpr
      exact (live_main φ a small (add i j)).trans (by simp only [sat,and_true])
    have same (u v : Bool) : G (u,v,true) = G (u,v,false) := by
      funext ⟨x,y,z⟩
      apply decide_eq_decide.mpr
      cases u <;> cases v <;> cases x <;> cases y <;> cases z <;> decide
    rw [eq]
    simp only [total,Weave.SharedFaces.all8,List.foldr_cons,List.foldr_nil,same,
      ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · rw [ite_eq_right sat]
    exact (spatial _ _ _ ((selected φ a small even).mpr sat)).1

theorem full (φ : CNF) (m : ℕ) (small : m ≤ φ.encode.length) (even : m%2=0) :
    let q := root φ m
    (∀ a : W, a.length=m → Board.geometry 2 q (main a) ∧ positive q a ∧
      Square 2 q (other a) ∧ (Square 2 q (main a) ↔ ¬possible φ a) ∧
      value q a = if possible φ a then 0 else 1) ∧
    ∀ a b : W, a.length=m → b.length=m → ∀ i j,
      obs 2 (packed q) (main a i) = obs 2 (packed q) (other b j) := by
  constructor
  · rintro a rfl
    exact ⟨geometry first φ a even,always φ a small,backup φ a small even,
      selected φ a small even,signal φ a small even⟩
  · exact fun a b ha hb => common_rows first second φ m a b ha hb

end
end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.always
#print axioms BarrierRoundTrip.Static.backup
#print axioms BarrierRoundTrip.Static.selected
#print axioms BarrierRoundTrip.Static.signal
#print axioms BarrierRoundTrip.Static.full
