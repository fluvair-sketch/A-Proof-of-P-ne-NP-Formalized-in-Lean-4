import RealQuery

/-! Ask the reader about replacements in a circuit implementing its own
fixed-length answer. Verification of a one-bit output runs the original
circuit unchanged and compares the proposed bit using an affine equality.
This is not an equality between the cost of a solver and that of its audit. -/
namespace GateSelf
namespace Net
variable {n : ℕ}

private def eqWire : Wire 2 := ![1,1,1]
private theorem eqWire_spec (a b : Vec 1) :
    Wire.eval eqWire (Fin.append a b) = 1 ↔ a 0 = b 0 := by
  have bit (x : F) : x = 0 ∨ x = 1 := by
    by_cases h : x = 0
    · exact Or.inl h
    right
    apply (ZMod.val_eq_one (by decide : 1 < 2) x).mp
    exact Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt x)) (ZMod.val_pos.mpr h)
  have value : Wire.eval eqWire (Fin.append a b) = 1 + (a 0 + b 0) := by
    unfold Wire.eval
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    change 1 * (1:F) + (1 * a 0 + 1 * b 0) = _
    simp
  rw [value]
  rcases bit (a 0) with ha | ha <;> rcases bit (b 0) with hb | hb <;>
    rw [ha,hb] <;> decide

def own (C : Net 1 n) : Net 1 (n+1) :=
  (C.leftOnly 1).chain (fun i : Fin 1 => src (Fin.natAdd n i)) (.done (fun _ => eqWire))

theorem own_spec (C : Net 1 n) (x : Vec n) (w : Vec 1) :
    Site.verified C.own x w ↔ w 0 = C.run x 0 := by
  simp only [Site.verified,own,chain_eval,src_eval,Fin.append_right,left_eval,run]
  exact eqWire_spec w (C.run x)

@[simp] theorem own_cost (C : Net 1 n) : C.own.cost = C.cost := by
  simp [own,chain_cost,leftOnly,cost]

theorem own_solves (C : Net 1 n) : Solves (Site.verified C.own) C := by
  intro x _ _
  exact (C.own_spec x _).mpr rfl

theorem own_iff (C D : Net 1 n) :
    Solves (Site.verified C.own) D ↔ ∀ x, D.run x 0 = C.run x 0 := by
  constructor
  · intro good x
    exact (C.own_spec _ _).mp (good x _ ((C.own_spec x (C.run x)).mpr rfl))
  · exact fun h x _ _ => (C.own_spec _ _).mpr (h x)
end Net

namespace Site
variable {n k : ℕ} (s : Site n 1 k)
open PNP.Transfer (Reader Correct)

/-- There is one graph, and the counterfactual is constructed from that graph. -/
theorem own_question (a : Wire k) {r : Reader} (hr : Correct r) :
    r.answers ((s.challenge s.original.own).encode a) [] = true ↔
      ∃ x, (s.bypass a).run x 0 ≠ s.original.run x 0 := by
  rw [s.question_iff _ _ hr]
  constructor
  · rintro ⟨x,_,_,bad⟩
    exact ⟨x,fun h => bad ((s.original.own_spec _ _).mpr h)⟩
  · rintro ⟨x,ne⟩
    exact ⟨x,s.original.run x,(s.original.own_spec _ _).mpr rfl,
      fun hh => ne ((s.original.own_spec _ _).mp hh)⟩

/-- The audit object has a cost of its own. Its two-output network includes
one copy of the bypass and two copies of the unchanged gate graph. -/
theorem own_audit_cost (a : Wire k) :
    (s.counterNet s.original.own a).cost + 1 = 3*s.original.cost := by
  rw [s.counter_cost,Net.own_cost];omega

theorem own_certificate {r : Reader} (hr : Correct r) :
    (∀ a, r.answers ((s.challenge s.original.own).encode a) [] = true) ↔
      ∃ S : Finset (Vec n), S.card ≤ k+2 ∧ s.Cert (verified s.original.own) S :=
  (s.asks_itself _ hr).symm.trans (s.certificate_iff _ s.original.own_solves)

end Site
end GateSelf
