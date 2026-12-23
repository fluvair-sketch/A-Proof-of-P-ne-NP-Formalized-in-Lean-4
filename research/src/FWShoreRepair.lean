import FWShorePocket

/-! Iterated substitutions.  Permit any number of additional consequences,
    and even a different safe overapproximation for each attempted merge.
    A minimal incompatible set forces EVERY member at its last step. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open scoped Classical
noncomputable section
variable {P : Packet} {R S : Links} {e : Features}

def critical (P : Packet) (S : Links) :=
  ¬safe P S ∧ ∀ p ∈ S, safe P (S.erase p)

theorem core (loss : ¬safe P R) : ∃ S ⊆ R, critical P S := by
  let bad := R.powerset.filter (fun s => ¬safe P s)
  have present : R ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),loss⟩
  obtain ⟨T,m,best⟩ := Finset.exists_min_image bad Finset.card ⟨R,present⟩
  obtain ⟨sub,no⟩ := Finset.mem_filter.mp m
  have inc := Finset.mem_powerset.mp sub
  refine ⟨T,inc,no,fun p hp => ?_⟩
  by_contra fails
  have cmp := best (T.erase p) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p T).trans inc),fails⟩)
  exact (Finset.card_erase_lt_of_mem hp).not_ge cmp

def conflict (P : Packet) (S : Links) (x y : Bits) :=
  x ∈ least P S ∧ ∃ z, z ∈ seeded P S y ∧ z ∈ banned P

theorem every_last (h : critical P S) (p : Bits × Bits) (m : p∈S) :
    let prev := S.erase p
    safe P prev ∧ (conflict P prev p.1 p.2 ∨ conflict P prev p.2 p.1) := by
  have ok := h.2 p m
  have fail : ¬safe P (insert (p.1,p.2) (S.erase p)) := by
    rw [Prod.mk.eta,Finset.insert_erase m]
    exact h.1
  exact ⟨ok,((first_loss ok).mp fail).imp (pinned ok).mp (pinned ok).mp⟩

/-- No common coding of the intermediate repairs is requested. Only a
    forbidden conclusion after a single forced seed is excluded. -/
def repair (P : Packet) (R : Links) :=
  ∀ S ⊆ R, safe P S → ∀ p ∈ R, p ∉ S →
    ¬conflict P S p.1 p.2 ∧ ¬conflict P S p.2 p.1

theorem repair_iff (init : safe P ∅) : repair P R ↔ safe P R := by
  constructor
  · intro good
    by_contra lost
    obtain ⟨S,x,y,sub,p,h,ok,dir⟩ := (witness init).mp lost
    obtain ⟨a,b⟩ := good S sub ok (x,y) p h
    exact dir.elim (fun v => a ((pinned ok).mp v)) (fun v => b ((pinned ok).mp v))
  intro ok S sub old p mem _
  have h := weaken (Finset.insert_subset mem sub) ok
  have no : ¬(split P S p.1 p.2 ∨ split P S p.2 p.1) :=
    fun d => (first_loss old).mpr d h
  exact ⟨fun c => no (.inl ((pinned old).mpr c)),fun c => no (.inr ((pinned old).mpr c))⟩

def completed (P : Packet) (e : Features) := least P (joins P e)
def costAfter (P : Packet) (e : Features) := bill P e (completed P e)

variable {j : ℕ} {A : TM j} {l : ℕ}
def priced (A : TM j) (l : ℕ) (e : Features) :=
  legal (Select.packet A l) e ∧
  costAfter (Select.packet A l) e ≤ (Shore.page A l).length^3

theorem finished (a : priced A l e) (ok : safe (Select.packet A l) (joins (Select.packet A l) e)) :
    Shore.page A l ∈ Shore.Q :=
  settle A l e _ a.1 ⟨closed _ _,respects_least _ _,ok⟩ a.2

theorem complete_repairs (init : safe (Select.packet A l) ∅) (a : priced A l e)
    (law : repair (Select.packet A l) (joins (Select.packet A l) e)) :
    Shore.page A l ∈ Shore.Q :=
  finished a ((repair_iff init).mp law)

theorem core_at_price (own : Shore.real A l) (a : priced A l e) :
    let P := Select.packet A l
    ∃ S ⊆ joins P e, S.Nonempty ∧ critical P S ∧
      ∀ p ∈ S, let prev := S.erase p
      safe P prev ∧ (conflict P prev p.1 p.2 ∨ conflict P prev p.2 p.1) := by
  intro P
  obtain ⟨S,sub,h⟩ := core (P:=P) (R:=joins P e)
    (fun ok => Shore.no own (finished a ok))
  have non : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun empty => h.1 (empty.symm ▸ natural own))
  exact ⟨S,sub,non,h,every_last h⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.repair_iff
#print axioms FinalWeave.ShoreGuard.complete_repairs
#print axioms FinalWeave.ShoreGuard.core_at_price
