import MotionPrefix

/-! If the final answers differ, use the first actual contact
with the first differing input cell. No program transformation is
required. Observations and histories refer to the original execution. -/
namespace KnotRoundTrip.Next.Motion
open Complexity
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)
variable {x y : W} {t i j n m : ℕ}

def bit (x : W) (t : ℕ) := (state M x t).output.cells 1
def actual (x : W) (t : ℕ) := M.reachesIn t (M.initCfg x) (state M x t)
def final (x : W) (t : ℕ) := actual M x t ∧ M.halted (state M x t)

theorem reached (x : W) (t : ℕ) {v : C M} (p : M.reachesIn t (M.initCfg x) v) :
    actual M x t := by
  have q : state M x t=v := M.runCfg_of_reachesIn p
  rw [actual,q];exact p

theorem during (h : actual M x t) (l : j≤t) : actual M x j := by
  obtain ⟨_,p,_⟩ := TM.reachesIn_prefix_internal h l
  exact reached _ _ _ p

theorem advance (h : M.halted (state M x j)) (l : j≤t) : state M x t=state M x j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [state,TM.runCfg_add]
  exact M.runCfg_of_halted h a

theorem compulsory (c : Cache.Cut x y i) (p : bit M x n≠bit M y n) :
    ∃ t<n, first M x i t := by
  have s : ∃ t, i<head M x t := by
    by_contra! r
    have v := agree M c.before c.lt.le (c.lt.trans_eq c.length).le
      (show ∀ j<n, head M x j ≤ i from fun j _ => r j)
    exact p (congrArg (fun a : Tape => a.cells 1) (v n le_rfl).1.2.2.2)
  let t := Nat.find s
  have e : i<head M x t := Nat.find_spec s
  have l (j : ℕ) (b : j<t) : head M x j ≤ i :=
    le_of_not_gt (Nat.find_min s b)
  have u : t<n := by
    by_contra! r
    have v := agree M c.before c.lt.le (c.lt.trans_eq c.length).le
      (show ∀ j<n, head M x j ≤ i from fun j b => l j (b.trans_le r))
    exact p (congrArg (fun a : Tape => a.cells 1) (v n le_rfl).1.2.2.2)
  obtain ⟨j,r,h⟩ := mile M e
  have a : j=t := le_antisymm r (by by_contra! q;have := l j q;omega)
  exact ⟨t,u,by rwa [←a],l⟩

theorem same_visit (c : Cache.Cut x y i) (h : first M x i t) :
    history M x y t ∧ first M y i t ∧ read M x t≠read M y t := by
  have q := agree M c.before c.lt.le (c.lt.trans_eq c.length).le h.2
  have e : head M y t=i+1 := (q t le_rfl).1.2.1.symm.trans h.1
  refine ⟨q,⟨e,fun j r => (q j r.le).1.2.1.symm.trans_le (h.2 j r)⟩,?_⟩
  have f := c.lt.trans_eq c.length
  rw [symbol M h.1 c.lt,symbol M e f]
  intro a
  exact c.distinct ((List.getElem?_eq_getElem c.lt).trans ((congrArg some
    (Cache.equal_bit a)).trans (List.getElem?_eq_getElem f).symm))

theorem needed (h : history M x y t) (p : bit M x n≠bit M y n) (l : t≤n) :
    ¬M.halted (state M x t) ∧ ¬M.halted (state M y t) := by
  have v := (h t le_rfl).1
  have a : M.halted (state M x t) ↔ M.halted (state M y t) :=
    ⟨fun r => v.1.symm.trans r,fun r => v.1.trans r⟩
  have r : ¬M.halted (state M x t) := by
    intro u
    apply p
    rw [bit,bit,advance M u l,advance M (a.mp u) l,v.2.2.2]
  exact ⟨r,mt a.mpr r⟩
end
end KnotRoundTrip.Next.Motion
