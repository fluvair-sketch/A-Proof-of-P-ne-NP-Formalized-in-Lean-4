import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Formal gate differences and restriction to one affine slice

`V m` consists of independent formal inputs, not roots of a query circuit.
`Circuit.query` is the separate pullback to actual roots. A column intervention
changes the inputs of *all* users of the selected product simultaneously.
-/

noncomputable section

namespace PNP.EqualityExtension

abbrev K := ZMod 2
abbrev V (m : ℕ) := Fin m → Bool → K
abbrev Gates (m : ℕ) := Fin m → K

variable {m : ℕ} {W U : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] {A : Type*}

private theorem bit_cases (a : K) : a = 0 ∨ a = 1 := by
  rw [← ZMod.val_eq_zero a, ← ZMod.val_eq_one (by decide : 1 < 2) a]
  have h := ZMod.val_lt a
  omega

private theorem twice (x : W) : x + x = 0 := by
  have h : (1 : K) + 1 = 0 := by decide
  rw [← one_smul K x, ← add_smul, h, zero_smul]

private theorem cancel_pair (x y : W) : x + y + y = x := by
  rw [add_assoc, twice, add_zero]

private theorem even_smul {n : ℕ} (h : Even n) (x : W) : n • x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [add_nsmul, twice]

/-- The two coordinate directions at product `i`. -/
def e (i : Fin m) (a : Bool) : V m := fun j b => if j = i ∧ b = a then 1 else 0

def unitGate (i : Fin m) : Gates m := fun j => if j = i then 1 else 0

def products (x : V m) : Gates m := fun i => x i false * x i true

/-- The strict row condition is the only causality assumption. The readout
is linear; its coefficient at gate `i` is its value on `unitGate i`. -/
structure Circuit (m : ℕ) (W : Type*) [AddCommGroup W] [Module K W] where
  B : Gates m →ₗ[K] V m
  earlier : ∀ (i : Fin m) (g h : Gates m), (∀ j < i, g j = h j) → B g i = B h i
  out : Gates m →ₗ[K] W

/-- Boolean difference in a formal direction. -/
def D (u : V m) (J : V m → W) (z : V m) : W := J z + J (z + u)

/-- The translate sum, with addresses (not distinct shift vectors) as indices. -/
def S (s : A → V m) (Q : Finset A) (J : V m → W) (z : V m) : W :=
  ∑ p ∈ Q, J (z + s p)

namespace Circuit

variable (C : Circuit m W)

/-- Parallel sweeps: after `n` steps, the first `n` products are stable. -/
private def sweep (z : V m) : ℕ → Gates m
  | 0 => 0
  | n + 1 => products (z + C.B (sweep z n))

def run (z : V m) := C.sweep z m

def wires (z : V m) := z + C.B (C.run z)

def Gamma (z : V m) := C.out (C.run z)

def column (i : Fin m) := C.B (unitGate i)

def coeff (i : Fin m) := C.out (unitGate i)

private theorem step_eq {z z' : V m} {g g' : Gates m} {i : Fin m}
    (hz : z i = z' i) (hg : ∀ j < i, g j = g' j) :
    products (z + C.B g) i = products (z' + C.B g') i := by
  simp only [products, Pi.add_apply, hz, C.earlier i g g' hg]

/-- The formal equations, proved from the order rather than postulated. -/
theorem run_eq (z : V m) : C.run z = products (C.wires z) := by
  have h : ∀ n, ∀ i : Fin m, i.val < n → C.sweep z n i = C.sweep z (n+1) i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      change products (z + C.B (C.sweep z n)) i = products (z + C.B (C.sweep z (n+1))) i
      apply C.step_eq rfl
      intro j hj
      exact ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
  funext i
  exact h m i i.isLt

/-- Conversely, every specified vector of actual wire values determines a
formal input. This is not an assertion that a root can realize that input. -/
theorem run_of_wires (x : V m) : C.run (x + C.B (products x)) = products x := by
  let z := x + C.B (products x)
  have hz : z + C.B (products x) = x := cancel_pair _ _
  have h : ∀ n, ∀ i : Fin m, i.val < n → C.sweep z n i = products x i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rw [sweep]
      calc
        _ = products (z + C.B (products x)) i := C.step_eq rfl fun j hj =>
          ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
        _ = _ := by rw [hz]
  funext i
  exact h m i i.isLt

/-- No gate up to and including `i` can use column `i`. -/
theorem column_zero (i j : Fin m) (hj : j ≤ i) : C.column i j = 0 := by
  have h := C.earlier j (unitGate i) 0 fun k hk => by
    simp [unitGate, ne_of_lt (lt_of_lt_of_le hk hj)]
  simpa [column] using h

/-- All four input settings will use the same two pre-switch input bits.
In particular a column shift cannot change either of them. -/
theorem wires_column (z : V m) (i : Fin m) (d : K) :
    C.wires (z + d • C.column i) i = C.wires z i := by
  have hz (j : Fin m) (hj : j ≤ i) : (z + d • C.column i) j = z j := by
    simp [C.column_zero i j hj]
  have h : ∀ n, ∀ j < i, C.sweep (z + d • C.column i) n j = C.sweep z n j := by
    intro n
    induction n with
    | zero => intro j _; rfl
    | succ n ih =>
      intro j hj
      rw [sweep, sweep]
      exact C.step_eq (hz j hj.le) fun k hk => ih k (lt_trans hk hj)
  change (z + d • C.column i) i + C.B (C.run (z + d • C.column i)) i = z i + C.B (C.run z) i
  rw [hz i le_rfl, C.earlier i (C.run (z + d • C.column i)) (C.run z) (h m)]

private theorem perturb (z dz : V m) (i : Fin m) (a : K)
    (hp : products (C.wires z + dz) = C.run z + a • unitGate i) :
    C.Gamma (z + dz + a • C.column i) = C.Gamma z + a • C.coeff i := by
  have h := C.run_of_wires (C.wires z + dz)
  rw [hp, map_add, map_smul] at h
  have hx : C.wires z + dz + (C.B (C.run z) + a • C.B (unitGate i)) =
      z + dz + a • C.column i := by
    rw [add_add_add_comm, wires, cancel_pair, add_assoc, column]
  rw [hx] at h
  unfold Gamma coeff
  rw [h, map_add, map_smul]

/-- The *same* response works for all four switches `u,v` and even a
simultaneous column shift `d`. The selected gate contributes `y • coeff i`
directly, but its users jointly see `y + d`. No fanout bound is needed. -/
theorem switch_response (z : V m) (i : Fin m) :
    ∃ R : K → W, ∀ u v d : K,
      let y := (C.wires z i false + u) * (C.wires z i true + v)
      C.Gamma (z + u • e i false + v • e i true + d • C.column i) =
        R (y + d) + y • C.coeff i := by
  let x := C.run z i
  refine ⟨fun t => C.Gamma (z + (x + t) • C.column i) + x • C.coeff i, ?_⟩
  intro u v d y
  let dz := u • e i false + v • e i true
  let w := z + (x + (y + d)) • C.column i
  have hw : C.wires w i = C.wires z i := C.wires_column z i _
  have hx : C.run w i = x := by
    unfold x
    rw [C.run_eq w, C.run_eq z]
    simp only [products, hw]
  have hp : products (C.wires w + dz) = C.run w + (x + y) • unitGate i := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Pi.add_apply, hx]
      simp [products, dz, e, hw, unitGate, ← add_assoc, twice, y]
    · have hzero : dz j = 0 := by funext b; simp [dz, e, hj]
      have hrun := congrFun (C.run_eq w) j
      rw [Pi.add_apply, hrun]
      simp [products, hzero, unitGate, hj]
  have ht : w + dz + (x + y) • C.column i =
      z + u • e i false + v • e i true + d • C.column i := by
    unfold w dz
    rw [add_right_comm z, add_assoc (z + _), ← add_smul, ← add_assoc x y d,
      add_right_comm (x + y) d, twice, zero_add, ← add_assoc z]
  have h := C.perturb w dz i (x + y) hp
  rw [ht, add_smul, ← add_assoc] at h
  exact h

/-- The inhomogeneous gate difference for the formal readout. -/
theorem gate_diff (i : Fin m) (z : V m) :
    D (e i false) (D (e i true) C.Gamma) z = D (C.column i) C.Gamma z + C.coeff i := by
  obtain ⟨R, h⟩ := C.switch_response z i
  have h00 := h 0 0 0
  have h01 := h 0 1 0
  have h10 := h 1 0 0
  have h11 := h 1 1 0
  have hd := h 0 0 1
  simp only [zero_smul, one_smul, add_zero] at h00 h01 h10 h11 hd
  unfold D
  rw [h11, h10, h01, hd, h00]
  rcases bit_cases (C.wires z i false) with hl | hl <;>
    rcases bit_cases (C.wires z i true) with hr | hr <;>
    simp only [hl, hr, zero_add, add_zero, twice, mul_zero, mul_one, zero_smul, one_smul, add_assoc]
  all_goals ac_rfl

end Circuit

/-! ## Even probes -/

def T (u : V m) (J : V m → W) (z : V m) := J (z + u)

theorem D_comm (u v : V m) (J : V m → W) : D u (D v J) = D v (D u J) := by
  funext z
  unfold D
  rw [add_right_comm z u v, add_add_add_comm]

theorem D_add (u : V m) (J H : V m → W) : D u (J + H) = D u J + D u H := by
  funext z
  exact add_add_add_comm (J z) (H z) (J (z + u)) (H (z + u))

theorem D_const (u : V m) (c : W) : D u (fun _ => c) = 0 := by
  funext z
  exact twice c

theorem D_const_add (u : V m) (c : W) (J : V m → W) :
    D u ((fun _ => c) + J) = D u J := by rw [D_add, D_const, zero_add]

theorem D_T (u v : V m) (J : V m → W) : D u (T v J) = T v (D u J) := by
  funext z
  unfold D T
  rw [add_right_comm z u v]

theorem S_add (s : A → V m) (Q : Finset A) (J H : V m → W) :
    S s Q (J + H) = S s Q J + S s Q H := by
  funext z
  simp only [S, Pi.add_apply, Finset.sum_add_distrib]

theorem S_T (s : A → V m) (Q : Finset A) (u : V m) (J : V m → W) :
    S s Q (T u J) = T u (S s Q J) := by
  funext z
  unfold S T
  exact Finset.sum_congr rfl fun p _ => congrArg J (add_right_comm z (s p) u)

theorem D_S (s : A → V m) (Q : Finset A) (u : V m) (J : V m → W) :
    D u (S s Q J) = S s Q (D u J) := by
  change S s Q J + T u (S s Q J) = S s Q (J + T u J)
  rw [S_add, S_T]

theorem S_const (s : A → V m) {Q : Finset A} (h : Even Q.card) (c : W) :
    S s Q (fun _ => c) = 0 := by
  funext z
  simp [S, even_smul h]

private theorem S_insert [DecidableEq A] (s : A → V m) {Q : Finset A} {a : A}
    (ha : a ∉ Q) (J : V m → W) : S s (insert a Q) J = T (s a) J + S s Q J := by
  funext z
  simp [S, T, ha]

theorem S_square (s : A → V m) (Q : Finset A) (J : V m → W) :
    S s Q (S s Q J) = Q.card • J := by
  classical
  induction Q using Finset.induction_on with
  | empty => funext z; simp [S]
  | @insert a Q ha ih =>
    have ht (H : V m → W) : T (s a) (T (s a) J + H) = J + T (s a) H := by
      funext z
      simp [T, cancel_pair]
    rw [S_insert s ha J, S_insert s ha, ht, S_add, S_T, ih, ← add_assoc, cancel_pair,
      Finset.card_insert_of_notMem ha, succ_nsmul, add_comm]

namespace Circuit

variable (C : Circuit m W) (s : A → V m) (b : A → W)

/-- The formal probe, with the address offsets retained. -/
def F (Q : Finset A) : V m → W := (fun _ => ∑ p ∈ Q, b p) + S s Q C.Gamma

/-- Only this expression is queried: `L` need not be onto the formal space. -/
def query {Root : Type*} [AddCommGroup Root] [Module K Root]
    (L : Root →ₗ[K] V m) (ℓ : Root →ₗ[K] W) (θ : Root) (p : A) : W :=
  ℓ θ + b p + C.Gamma (L θ + s p)

theorem query_probe {Root : Type*} [AddCommGroup Root] [Module K Root]
    (L : Root →ₗ[K] V m) (ℓ : Root →ₗ[K] W) (θ : Root) {Q : Finset A} (h : Even Q.card) :
    ∑ p ∈ Q, C.query s b L ℓ θ p = C.F s b Q (L θ) := by
  simp only [query, F, S, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, even_smul h,
    zero_add]

theorem zero_gates (C₀ : Circuit 0 W) (s₀ : A → V 0) (b₀ : A → W) (Q : Finset A)
    (z : V 0) : C₀.F s₀ b₀ Q z = ∑ p ∈ Q, b₀ p := by
  have hg (w : V 0) : C₀.run w = 0 := by funext i; exact Fin.elim0 i
  simp only [F, Pi.add_apply, S, Gamma, hg, map_zero, Finset.sum_const_zero, add_zero]

theorem gate_diff_fun (i : Fin m) :
    D (e i false) (D (e i true) C.Gamma) = D (C.column i) C.Gamma + (fun _ => C.coeff i) :=
  funext (C.gate_diff i)

/-- The even address sum, not the root map, kills the direct coefficient. -/
theorem F_gate_diff {Q : Finset A} (h : Even Q.card) (i : Fin m) :
    D (e i false) (D (e i true) (C.F s b Q)) = D (C.column i) (C.F s b Q) := by
  unfold F
  rw [D_const_add, D_const_add, D_S, D_S, D_S, C.gate_diff_fun, S_add, S_const s h, add_zero]

theorem S_F {Q : Finset A} (h : Even Q.card) : S s Q (C.F s b Q) = 0 := by
  rw [F, S_add, S_const s h, S_square, even_smul h, zero_add]

end Circuit

/-! ## Finite difference induction

Instead of a top-degree calculation for arbitrary solutions, induct on the
finite set of directions not yet known to be periods. Every difference
inherits all old periods, and adds its own direction to them.
-/

theorem D_zero (u : V m) : D u (0 : V m → W) = 0 := D_const u 0

theorem D_self (u : V m) (J : V m → W) : D u (D u J) = 0 := by
  funext z
  unfold D
  rw [cancel_pair, add_comm (J (z + u)) (J z), twice, Pi.zero_apply]

theorem D_add_dir (u v : V m) (J : V m → W) :
    D (u + v) J = D u J + D v J + D u (D v J) := by
  funext z
  change D (u + v) J z = D u J z + D v J z + (D v J z + D v J (z + u))
  rw [← add_assoc, cancel_pair]
  unfold D
  rw [← add_assoc (J z + J (z + u)), cancel_pair, add_assoc z]

theorem difference_induction (R : (V m → W) → Prop) (hz : R 0)
    (step : ∀ J, (∀ v, R (D v J)) → R J) : ∀ J, R J := by
  classical
  suffices aux : ∀ s : Finset (V m), ∀ J, (∀ v ∉ s, D v J = 0) → R J from
    fun J => aux Finset.univ J fun v hv => (hv (Finset.mem_univ v)).elim
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro J hs
    apply step
    intro v
    by_cases hv : v ∈ s
    · apply ih _ (Finset.erase_ssubset hv)
      intro u hu
      by_cases huv : u = v
      · subst u; exact D_self v J
      · have h : u ∉ s := fun hmem => hu (Finset.mem_erase.mpr ⟨huv, hmem⟩)
        rw [D_comm, hs u h, D_zero]
    · rw [hs v hv]
      exact hz

/-- Only spanning is needed here, not directness or a dimension equality.
The implication from a sharp degree witness to this geometric condition
is a separate step. -/
def Circuit.Generates (C : Circuit m W) (s : A → V m) (Q : Finset A)
    (P : Submodule K (V m)) : Prop :=
  P ⊔ Submodule.span K (Set.range C.column) ⊔ Submodule.span K {∑ p ∈ Q, s p} = ⊤

/-- The homogeneous system applies to words as well as scalars. -/
structure Solution (C : Circuit m W) (s : A → V m) (Q : Finset A) (J : V m → U) : Prop where
  probe : S s Q J = 0
  gate : ∀ i, D (e i false) (D (e i true) J) = D (C.column i) J

theorem Circuit.F_solution (C : Circuit m W) (s : A → V m) (b : A → W)
    {Q : Finset A} (h : Even Q.card) : Solution C s Q (C.F s b Q) :=
  ⟨C.S_F s b h, C.F_gate_diff s b h⟩

variable {C : Circuit m W} {s : A → V m} {Q : Finset A}
  {P : Submodule K (V m)} {J : V m → U}

theorem Solution.diff (h : Solution C s Q J) (u : V m) : Solution C s Q (D u J) := by
  constructor
  · rw [← D_S, h.probe, D_zero]
  · intro i
    rw [D_comm (e i true) u, D_comm (e i false) u, h.gate, D_comm]

/-- If every second difference is zero, the first difference is linear in
its direction. The probe then kills the sum of shifts, and the gate
equations kill every column. -/
private theorem first_differences_zero (he : Even Q.card) (hg : C.Generates s Q P)
    (h : Solution C s Q J) (hp : ∀ p ∈ P, D p J = 0)
    (hh : ∀ u v, D u (D v J) = 0) : ∀ v, D v J = 0 := by
  have h0 : D 0 J = 0 := by funext z; simp [D, twice]
  let L : V m →ₗ[K] (V m → U) :=
    { toFun := fun v => D v J
      map_add' := fun u v => by rw [D_add_dir, hh, add_zero]
      map_smul' := fun a v => by
        rcases bit_cases a with rfl | rfl <;> simp [h0] }
  have ha : L (∑ p ∈ Q, s p) = 0 := by
    rw [map_sum]
    change ∑ p ∈ Q, D (s p) J = 0
    funext z
    rw [Finset.sum_apply]
    simp only [D, Finset.sum_add_distrib, Finset.sum_const, even_smul he, zero_add]
    exact congrFun h.probe z
  have hle : (⊤ : Submodule K (V m)) ≤ LinearMap.ker L := by
    unfold Circuit.Generates at hg
    rw [← hg, sup_le_iff, sup_le_iff, Submodule.span_le, Submodule.span_singleton_le_iff_mem]
    refine ⟨⟨fun p hmem => LinearMap.mem_ker.mpr (hp p hmem), ?_⟩, LinearMap.mem_ker.mpr ha⟩
    rintro _ ⟨i, rfl⟩
    change D (C.column i) J = 0
    rw [← h.gate, hh]
  exact fun v => LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := v)))

/-- First induction: invariance in all slice directions forces constancy.
The induction hypothesis is used for *every* ambient difference. -/
theorem Solution.all_periods (h : Solution C s Q J) (he : Even Q.card)
    (hg : C.Generates s Q P) (hp : ∀ p ∈ P, D p J = 0) : ∀ v, D v J = 0 := by
  refine difference_induction (fun H : V m → U => Solution C s Q H →
    (∀ p ∈ P, D p H = 0) → ∀ v, D v H = 0) ?_ ?_ J h hp
  · exact fun _ _ v => D_zero v
  · intro H ih hH hP
    apply first_differences_zero he hg hH hP
    intro u v
    apply ih v (hH.diff v) _ u
    intro p hmem
    rw [D_comm, hP p hmem, D_zero]

/-- Second induction: it now suffices to take differences *within* the
single given slice. Its base point is fixed throughout the induction. -/
theorem Solution.zero_of_slice (h : Solution C s Q J) (he : Even Q.card)
    (hg : C.Generates s Q P) (a : V m) (hz : ∀ p ∈ P, J (a + p) = 0) : J = 0 := by
  refine difference_induction (fun H : V m → U => Solution C s Q H →
    (∀ p ∈ P, H (a + p) = 0) → H = 0) ?_ ?_ J h hz
  · exact fun _ _ => rfl
  · intro H ih hH hZ
    have hp : ∀ p ∈ P, D p H = 0 := by
      intro p hmem
      apply ih p (hH.diff p)
      intro q hq
      rw [D, add_assoc a q p, hZ q hq, hZ _ (P.add_mem hq hmem), zero_add]
    have ha : H a = 0 := by simpa using hZ 0 P.zero_mem
    funext z
    have ht := congrFun (hH.all_periods he hg hp (a + z)) a
    simpa [D, ← add_assoc, twice, ha] using ht

/-- A period observed on any one complete affine slice is global. -/
theorem Circuit.period_of_slice (C : Circuit m W) (s : A → V m) (b : A → W)
    (he : Even Q.card) (hg : C.Generates s Q P) (a u : V m)
    (hz : ∀ p ∈ P, D u (C.F s b Q) (a + p) = 0) : D u (C.F s b Q) = 0 :=
  ((C.F_solution s b he).diff u).zero_of_slice he hg a hz

/-! ## Interpolation by translates of a point indicator -/

variable {Y : Type*} [AddCommGroup Y] [Module K Y]

theorem D_map (L : U →ₗ[K] Y) (u : V m) (H : V m → U) :
    D u (L ∘ H) = L ∘ D u H := by
  funext z
  exact (map_add L (H z) (H (z + u))).symm

theorem S_map (L : U →ₗ[K] Y) (s : A → V m) (Q : Finset A) (H : V m → U) :
    S s Q (L ∘ H) = L ∘ S s Q H := by
  funext z
  simp only [S, Function.comp_apply, map_sum]

theorem D_sum {ι : Type*} (u : V m) (I : Finset ι) (H : ι → V m → U) :
    D u (∑ i ∈ I, H i) = ∑ i ∈ I, D u (H i) := by
  funext z
  simp only [D, Finset.sum_apply, Finset.sum_add_distrib]

theorem Solution.map (h : Solution C s Q J) (L : U →ₗ[K] Y) : Solution C s Q (L ∘ J) := by
  constructor
  · rw [S_map, h.probe]
    funext z
    exact map_zero L
  · intro i
    rw [D_map, D_map, D_map, h.gate]

theorem Solution.translate (h : Solution C s Q J) (v : V m) : Solution C s Q (T v J) := by
  constructor
  · rw [S_T, h.probe]
    rfl
  · intro i
    rw [D_T, D_T, D_T, h.gate]

theorem Solution.add {H : V m → U} (h : Solution C s Q J) (k : Solution C s Q H) :
    Solution C s Q (J + H) := by
  constructor
  · rw [S_add, h.probe, k.probe, zero_add]
  · intro i
    rw [D_add, D_add, D_add, h.gate, k.gate]

theorem Solution.sum {ι : Type*} (I : Finset ι) (H : ι → V m → U)
    (h : ∀ i, Solution C s Q (H i)) : Solution C s Q (∑ i ∈ I, H i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    constructor
    · funext z; simp [S]
    · intro i; rw [D_zero, D_zero, D_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Solution.eq_of_slice {H : V m → U} (h : Solution C s Q J) (k : Solution C s Q H)
    (he : Even Q.card) (hg : C.Generates s Q P) (a : V m)
    (hz : ∀ p ∈ P, J (a + p) = H (a + p)) : J = H := by
  have h0 : J + H = 0 := by
    apply (h.add k).zero_of_slice he hg a
    intro p hp
    rw [Pi.add_apply, hz p hp, twice]
  exact (cancel_pair J H).symm.trans (by rw [h0, zero_add])

/-- The point `a` is the unique nonzero point *on its slice*. No condition
is imposed on the other cosets. The coefficients are the actual slice values. -/
theorem Solution.expand [Fintype P] {G : V m → W} (h : Solution C s Q J)
    (he : Even Q.card) (hg : C.Generates s Q P) (hG : Solution C s Q G)
    (a : V m) (μ : W →ₗ[K] K) (hμ : μ (G a) = 1)
    (hz : ∀ p ∈ P, p ≠ 0 → G (a + p) = 0) :
    J = ∑ p : P, (μ.smulRight (J (a + p.val))) ∘ T p.val G := by
  classical
  let R (p : P) := (μ.smulRight (J (a + p.val))) ∘ T p.val G
  have hr (p : P) : Solution C s Q (R p) :=
    (hG.translate p.val).map (μ.smulRight (J (a + p.val)))
  apply h.eq_of_slice (Solution.sum Finset.univ R hr) he hg a
  intro q hq
  symm
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨q, hq⟩ : P)]
  · change μ (G (a + q + q)) • J (a + q) = J (a + q)
    rw [cancel_pair, hμ, one_smul]
  · intro p _ hp
    have hne : q + p.val ≠ 0 := by
      intro hsum
      apply hp
      apply Subtype.ext
      change p.val = q
      calc
        _ = q + p.val + q := by rw [add_right_comm, twice, zero_add]
        _ = q := by rw [hsum, zero_add]
    change μ (G (a + q + p.val)) • J (a + p.val) = 0
    rw [add_assoc, hz _ (P.add_mem hq p.property) hne, map_zero, zero_smul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- Every period of a solution with a point-indicator slice is a period of
*every* solution, with unrelated output space. -/
theorem Solution.shared_period {G : V m → W} (h : Solution C s Q J)
    (he : Even Q.card) (hg : C.Generates s Q P) (hG : Solution C s Q G)
    (a : V m) (hne : G a ≠ 0) (hz : ∀ p ∈ P, p ≠ 0 → G (a + p) = 0)
    (v : V m) (hv : D v G = 0) : D v J = 0 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one K hne
  rw [h.expand he hg hG a μ hμ hz, D_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [D_map, D_T, hv]
  funext z
  exact map_zero _

private theorem in_line {x c : W} (hc : c ≠ 0)
    (h : ∀ L : W →ₗ[K] W, L c = 0 → L x = 0) : x = 0 ∨ x = c := by
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one K hc
  have hz := h (LinearMap.id - μ.smulRight c) (by
    change c - μ c • c = 0
    rw [hμ, one_smul, sub_self])
  change x - μ x • c = 0 at hz
  have hx := sub_eq_zero.mp hz
  rcases bit_cases (μ x) with h0 | h1
  · left; rwa [h0, zero_smul] at hx
  · right; rwa [h1, one_smul] at hx

theorem Solution.kill_peak (h : Solution C s Q J) (he : Even Q.card)
    (hg : C.Generates s Q P) (a : V m) (hz : ∀ p ∈ P, p ≠ 0 → J (a + p) = 0)
    (L : U →ₗ[K] Y) (hL : L (J a) = 0) : L ∘ J = 0 := by
  apply (h.map L).zero_of_slice he hg a
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0, hL]
  · simp [hz p hp hp0]

theorem Solution.image_of_slice (h : Solution C s Q J) (he : Even Q.card)
    (hg : C.Generates s Q P) (a : V m) (hne : J a ≠ 0)
    (hz : ∀ p ∈ P, p ≠ 0 → J (a + p) = 0) (z : V m) : J z = 0 ∨ J z = J a :=
  in_line hne fun L hL => congrFun (h.kill_peak he hg a hz L hL) z

/-- A difference kills the inhomogeneous gate coefficients. Its projection
solves the probe equation precisely when the projected probe has that period. -/
theorem Circuit.gamma_solution (C : Circuit m W) (s : A → V m) (b : A → W)
    (w : V m) (L : W →ₗ[K] U) (hw : D w (L ∘ C.F s b Q) = 0) :
    Solution C s Q (L ∘ D w C.Gamma) := by
  constructor
  · rw [S_map]
    rw [D_map, F, D_const_add, D_S] at hw
    exact hw
  · intro i
    rw [D_map, D_map, D_map, D_comm (e i true) w, D_comm (e i false) w,
      C.gate_diff_fun, D_add, D_const, add_zero, D_comm]

theorem Circuit.gamma_of_periods (C : Circuit m W) (s : A → V m) (b : A → W)
    (he : Even Q.card) (hg : C.Generates s Q P) (a : V m) (hne : C.F s b Q a ≠ 0)
    (hz : ∀ p ∈ P, p ≠ 0 → C.F s b Q (a + p) = 0)
    (v w : V m) (hv : D v (C.F s b Q) = 0) (hw : D w (C.F s b Q) = 0) :
    D v (D w C.Gamma) = 0 := by
  have h : Solution C s Q (D w C.Gamma) :=
    C.gamma_solution s b w (LinearMap.id : W →ₗ[K] W) hw
  exact h.shared_period he hg (C.F_solution s b he) a hne hz v hv

theorem Circuit.gamma_mixed (C : Circuit m W) (s : A → V m) (b : A → W)
    (he : Even Q.card) (hg : C.Generates s Q P) (a : V m) (hne : C.F s b Q a ≠ 0)
    (hz : ∀ p ∈ P, p ≠ 0 → C.F s b Q (a + p) = 0)
    (w : V m) (hw : D w (C.F s b Q) = 0) (t z : V m) :
    D t (D w C.Gamma) z = 0 ∨ D t (D w C.Gamma) z = C.F s b Q a := by
  apply in_line hne
  intro L hL
  have hf := C.F_solution s b he
  have ht : D t (L ∘ C.F s b Q) = 0 := by rw [hf.kill_peak he hg a hz L hL, D_zero]
  have h := (C.gamma_solution s b t L ht).shared_period he hg hf a hne hz w hw
  rw [D_map, D_comm w t] at h
  exact congrFun h z

end PNP.EqualityExtension
