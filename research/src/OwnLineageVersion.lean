import OwnLineageChain

/-! A version belongs to a particular chain. An effective write to
a non-marker cell is recorded even if its letter stays the same.
Age is counted backward, so the least age is the latest event. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section
variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h : ℕ}

def Row.put (r : Row P) (x : Writable) : Option Γ :=
  let m := r.ctrl
  let d := P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead)
    (fun _ => r.old (.inr false)) (r.old (.inr true))
  match x with
  | .work p => if m.workHead≠0 ∧ p=m.workHead then some (d.2.1 0).toΓ else none
  | .out p => if m.outHead≠0 ∧ p=m.outHead then some d.2.2.1.toΓ else none

theorem Row.update (r : Row P) (a : Addr) (j : Fin 2) :
    (r.post a).values j=(r.put (a j)).getD (r.pre.values j) := by
  simp only [post,pre,Staged.contents,nextCell,put]
  cases a j <;> dsimp only <;> split <;> rfl

namespace Chain
variable (C : Chain P S t h a n)

def value (j : Fin 2) (i : ℕ) := (C.node i).values j

theorem update (j : Fin 2) (i : ℕ) (l : i<min t h) :
    C.value j i=((C.log i).put (a j)).getD (C.value j (i+1)) := by
  obtain ⟨_,old,new⟩ := C.edge _ l
  unfold value
  rw [←old,←new]
  exact Row.update _ _ _

def event (j : Fin 2) (strict : Bool) (i : ℕ) :=
  (C.log i).put (a j)=some (C.value j i) ∧
    (strict=true → C.value j (i+1)≠C.value j i)

/-- The receipt is either inherited at the start of this window
or identifies a concrete age, hence a concrete decoded row. -/
def Latest (j : Fin 2) (strict : Bool) : Option ℕ → Prop
  | none =>
    (∀ i<min t h, ¬C.event j strict i) ∧
    ∀ i≤min t h, C.value j i=n.values j
  | some k =>
    k<min t h ∧ C.event j strict k ∧
    (C.log k).put (a j)=some (n.values j) ∧
    (∀ i<k, ¬C.event j strict i) ∧ ∀ i≤k, C.value j i=n.values j

theorem stable (j : Fin 2) (strict : Bool) (b : ℕ) (le : b≤min t h)
    (away : ∀ i<b, ¬C.event j strict i) : ∀ i≤b, C.value j i=n.values j := by
  intro i l
  induction i with
  | zero => rw [value,C.root]
  | succ i ih =>
    have near := ih (by omega)
    apply Eq.trans _ near
    by_contra ne
    apply away i l
    refine ⟨?_,fun _ => ne⟩
    have u := C.update j i (by omega)
    cases e : (C.log i).put (a j) with
    | none =>
      rw [e] at u
      exact (ne u.symm).elim
    | some s =>
      rw [e] at u
      exact congrArg some u.symm

theorem recent (j : Fin 2) (strict : Bool) : ∃ k, C.Latest j strict k := by
  by_cases one : ∃ i, i<min t h ∧ C.event j strict i
  · let k := Nat.find one
    obtain ⟨l,hit⟩ := Nat.find_spec one
    have away : ∀ i<k, ¬C.event j strict i := fun i r a =>
      Nat.find_min one r ⟨r.trans l,a⟩
    have same := C.stable j strict k l.le away
    exact ⟨some k,l,hit,hit.1.trans (congrArg some (same k le_rfl)),away,same⟩
  have free : ∀ i<min t h, ¬C.event j strict i := fun i l e => one ⟨i,l,e⟩
  exact ⟨none,free,C.stable j strict _ le_rfl free⟩

theorem unique (j : Fin 2) (strict : Bool) {k l : Option ℕ}
    (p : C.Latest j strict k) (q : C.Latest j strict l) : k=l := by
  cases k <;> cases l
  · rfl
  · exact (p.1 _ q.1 q.2.1).elim
  · exact (q.1 _ p.1 p.2.1).elim
  exact congrArg some (le_antisymm (le_of_not_gt (fun e => p.2.2.2.1 _ e q.2.1))
    (le_of_not_gt (fun e => q.2.2.2.1 _ e p.2.1)))

/-- A same-letter write can strictly precede the last change in
backward order. Its stamp does not erase that earlier source. -/
theorem order (j : Fin 2) {w k : ℕ}
    (write : C.Latest j false (some w)) (change : C.Latest j true (some k)) :
    w≤k ∧ (C.value j (w+1)=n.values j ↔ w<k) := by
  have le : w≤k := le_of_not_gt (fun e =>
    write.2.2.2.1 k e ⟨change.2.1.1,fun _ => change.2.1.2 rfl⟩)
  refine ⟨le,?_,fun e => change.2.2.2.2 _ e⟩
  intro u
  apply lt_of_le_of_ne le
  intro eq
  subst k
  exact change.2.1.2 rfl (u.trans (write.2.2.2.2 _ le_rfl).symm)

/-- Both ordered positions use C, including on the portions between
their two selected ages. -/
structure Diary where
  writes : Fin 2 → Option ℕ
  changes : Fin 2 → Option ℕ
  write : ∀ j, C.Latest j false (writes j)
  change : ∀ j, C.Latest j true (changes j)

def report : C.Diary where
  writes j := (C.recent j false).choose
  changes j := (C.recent j true).choose
  write j := (C.recent j false).choose_spec
  change j := (C.recent j true).choose_spec

theorem inherited (j : Fin 2) (p : C.report.changes j=none) :
    C.value j (min t h)=n.values j := by
  have h := C.report.change j
  rw [p] at h
  exact h.2 _ le_rfl

theorem changed (j : Fin 2) {k : ℕ} (p : C.report.changes j=some k) :
    k<min t h ∧ Kept P S (t-(k+1)) (h-(k+1)) a (C.log k) ∧
    (C.log k).put (a j)=some (n.values j) ∧
    (C.log k).old (.inl j)≠n.values j ∧ ∀ i≤k, C.value j i=n.values j := by
  have u := C.report.change j
  rw [p] at u
  obtain ⟨e,old,_⟩ := C.edge k u.1
  refine ⟨u.1,e,u.2.2.1,?_,u.2.2.2.2⟩
  change (C.log k).pre.values j≠_
  rw [old,←u.2.2.2.2 k le_rfl]
  exact u.2.1.2 rfl

end Chain
end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.Chain.report
#print axioms CoastlineQ.Own.Lineage.Chain.changed
#print axioms CoastlineQ.Own.Lineage.Chain.order
