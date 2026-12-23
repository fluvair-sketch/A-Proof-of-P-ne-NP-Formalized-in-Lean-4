import ContextEndpoint

/-!
# Moving a single parity defect without changing any recorded edge

`H` consists of the unread vertices. Edges have names, so parallel edges
are distinct. Their orientations only label their two ends. On `H`, `Walk`
is connectivity in the induced graph; outside `H` only a zero-step walk
is possible. Thus leaving a defect where it is always costs nothing.
-/

namespace HiddenWalk
open GateSelf

variable {V E : Type}

def free (L R : E → V) (H : Set V) (e : E) : Prop := L e ∈ H ∧ R e ∈ H

inductive Walk (L R : E → V) (H : Set V) : V → V → Prop where
  | refl (u : V) : Walk L R H u u
  | lr {u : V} (e : E) (he : free L R H e) (prev : Walk L R H u (L e)) :
      Walk L R H u (R e)
  | rl {u : V} (e : E) (he : free L R H e) (prev : Walk L R H u (R e)) :
      Walk L R H u (L e)

/-- Preserve the actual bit of every exposed edge, not just the read parities. -/
def Agrees (L R : E → V) (H : Set V) (x y : E → F) : Prop :=
  ∀ e, ¬ free L R H e → x e = y e

def toggle [DecidableEq E] (x : E → F) (e : E) : E → F :=
  fun f => x f + (if f = e then 1 else 0)

variable {L R : E → V} {H : Set V} {u v : V} {x y z : E → F}

theorem Agrees.trans (hxy : Agrees L R H x y) (hyz : Agrees L R H y z) :
    Agrees L R H x z := fun e he => (hxy e he).trans (hyz e he)

theorem Agrees.at_read (hxy : Agrees L R H x y) (hu : u ∉ H) {e : E}
    (he : u = L e ∨ u = R e) : x e = y e := by
  apply hxy e
  intro hf
  rcases he with rfl | rfl
  · exact hu hf.1
  · exact hu hf.2

theorem agrees_toggle [DecidableEq E] (x : E → F) {e : E} (he : free L R H e) :
    Agrees L R H x (toggle x e) := by
  intro f hf
  have hne : f ≠ e := fun h => hf (h.symm ▸ he)
  simp [toggle, hne]

private theorem twice : ∀ b : F, b + b = 0 := by decide

variable [DecidableEq V]

def point (u w : V) : F := if w = u then 1 else 0

variable [Fintype E]

/-- Count both incidences of an edge. A loop contributes twice, hence zero. -/
def value (L R : E → V) (x : E → F) (w : V) : F :=
  ∑ e, x e * (point (L e) w + point (R e) w)

def Single (L R : E → V) (target : V → F) (x : E → F) (u : V) : Prop :=
  ∀ w, value L R x w + target w = point u w

variable {target : V → F}

theorem value_eq_incident (distinct : ∀ e, L e ≠ R e) (x : E → F) (w : V) :
    value L R x w = ∑ e, if w = L e ∨ w = R e then x e else 0 := by
  unfold value
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : w = L e
  · subst w
    simp [point, distinct e]
  by_cases hr : w = R e
  · subst w
    simp [point, (distinct e).symm]
  · simp [point, hl, hr]

/-- A toggle adds exactly the two endpoint indicators. -/
theorem value_toggle [DecidableEq E] (L R : E → V) (x : E → F) (e : E) (w : V) :
    value L R (toggle x e) w = value L R x w + (point (L e) w + point (R e) w) := by
  simp only [value, toggle, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toggle_lr [DecidableEq E] {e : E} (hx : Single L R target x (L e)) :
    Single L R target (toggle x e) (R e) := by
  intro w
  rw [value_toggle, add_right_comm, hx w, ← add_assoc, twice, zero_add]

theorem toggle_rl [DecidableEq E] {e : E} (hx : Single L R target x (R e)) :
    Single L R target (toggle x e) (L e) := by
  intro w
  rw [value_toggle, add_right_comm, hx w, add_comm (point (L e) w) (point (R e) w),
    ← add_assoc, twice, zero_add]

/-- Move the defect one step at a time. No finiteness of the vertex set is needed. -/
theorem transport (hx : Single L R target x u) (hw : Walk L R H u v) :
    ∃ y, Agrees L R H x y ∧ Single L R target y v := by
  classical
  revert hx
  induction hw with
  | refl => exact fun hx => ⟨x, fun _ _ => rfl, hx⟩
  | lr e he _ ih =>
      intro hx
      obtain ⟨y, hxy, hy⟩ := ih hx
      exact ⟨toggle y e, hxy.trans (agrees_toggle y he), toggle_lr hy⟩
  | rl e he _ ih =>
      intro hx
      obtain ⟨y, hxy, hy⟩ := ih hx
      exact ⟨toggle y e, hxy.trans (agrees_toggle y he), toggle_rl hy⟩

theorem sum_point (S : Finset V) (u : V) :
    (∑ w ∈ S, point u w) = if u ∈ S then 1 else 0 :=
  Finset.sum_ite_eq' S u (fun _ => (1 : F))

/-- Every edge contributes its bit once per endpoint in the cut side `S`. -/
theorem sum_value (L R : E → V) (x : E → F) (S : Finset V) :
    (∑ w ∈ S, value L R x w) =
      ∑ e, x e * ((if L e ∈ S then 1 else 0) + (if R e ∈ S then 1 else 0)) := by
  unfold value
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_point, sum_point]

/-- Free edges cancel within either side. All crossing bits are recorded. -/
theorem cut_invariant (hxy : Agrees L R H x y) (S : Finset V)
    (closed : ∀ e, free L R H e → (L e ∈ S ↔ R e ∈ S)) :
    (∑ w ∈ S, value L R x w) = ∑ w ∈ S, value L R y w := by
  rw [sum_value, sum_value]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : free L R H e
  · simp only [closed e he, twice, mul_zero]
  · rw [hxy e he]

/-- With one residual defect, a closed cut cannot separate its old and new sites. -/
theorem same_side (hx : Single L R target x u) (hy : Single L R target y v)
    (hxy : Agrees L R H x y) (S : Finset V)
    (closed : ∀ e, free L R H e → (L e ∈ S ↔ R e ∈ S)) : u ∈ S ↔ v ∈ S := by
  have h : (∑ w ∈ S, (value L R x w + target w)) =
      ∑ w ∈ S, (value L R y w + target w) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, cut_invariant hxy S closed]
  unfold Single at hx hy
  simp only [hx, hy, sum_point] at h
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv] at h ⊢

variable [Fintype V]

/-- Take the cut side consisting of all vertices reachable from `u`. -/
theorem walk_of_agrees (hx : Single L R target x u) (hy : Single L R target y v)
    (hxy : Agrees L R H x y) : Walk L R H u v := by
  classical
  let S := Finset.univ.filter (fun w => Walk L R H u w)
  have mem (w : V) : w ∈ S ↔ Walk L R H u w := by simp [S]
  have closed (e : E) (he : free L R H e) : L e ∈ S ↔ R e ∈ S := by
    rw [mem, mem]
    exact ⟨fun h => .lr e he h, fun h => .rl e he h⟩
  exact (mem v).mp ((same_side hx hy hxy S closed).mp ((mem u).mpr (.refl u)))

/-- Exact transport criterion for a fixed starting assignment and fixed target. -/
theorem transport_iff (hx : Single L R target x u) :
    (∃ y, Agrees L R H x y ∧ Single L R target y v) ↔ Walk L R H u v := by
  constructor
  · rintro ⟨y, hxy, hy⟩
    exact walk_of_agrees hx hy hxy
  · exact transport hx

end HiddenWalk
