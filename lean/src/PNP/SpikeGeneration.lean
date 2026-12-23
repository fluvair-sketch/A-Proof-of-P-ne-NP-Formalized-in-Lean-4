import PNP.EqualityExtension

/-!
# A sharp slice forces generation

An order `r+1` difference using only the final `r` gates must use both input
coordinates of the first of those gates. Eliminate those two coordinates and
apply the gate identity. This inductive argument avoids choosing polynomial
representatives or assuming a rank or top-degree formula.
-/

noncomputable section
namespace PNP.EqualityExtension

open Module (finrank)

variable {m n : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
  {P H : Submodule K (V m)} {J G : V m → W} {u v : V m}

private theorem binary (c : K) : c = 0 ∨ c = 1 := by
  rw [← ZMod.val_eq_zero c, ← ZMod.val_eq_one (by decide : 1 < 2) c]
  have h := ZMod.val_lt c
  omega

private theorem dup (x : W) : x + x = 0 := by
  have h : (1 : K) + 1 = 0 := by decide
  rw [← one_smul K x, ← add_smul, h, zero_smul]

private theorem undo (x y : W) : x + y + y = x := by rw [add_assoc, dup, add_zero]

/-- Some iterated difference using `n` directions from `P` is nonzero. -/
def High (P : Submodule K (V m)) : ℕ → (V m → W) → Prop
  | 0, J => J ≠ 0
  | n+1, J => ∃ x ∈ P, High P n (D x J)

namespace High

private theorem nonzero (h : High P n J) : J ≠ 0 := by
  induction n generalizing J with
  | zero => exact h
  | succ n ih =>
    obtain ⟨x, _, hx⟩ := h
    intro h0
    exact ih hx (by rw [h0, D_zero])

private theorem no_const (c : W) : ¬High P (n+1) (fun _ => c) := by
  rintro ⟨x, _, hx⟩
  exact hx.nonzero (D_const x c)

private theorem mono (h : High P n J) (hle : P ≤ H) : High H n J := by
  induction n generalizing J with
  | zero => exact h.nonzero
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := h
    exact ⟨x, hle hx, ih ht⟩

private theorem of_diff (h : High P n (D u J)) : High P n J := by
  induction n generalizing J with
  | zero =>
    intro hz
    exact h.nonzero (by rw [hz, D_zero])
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := h
    rw [D_comm] at ht
    exact ⟨x, hx, ih ht⟩

private theorem of_add (h : High P n (J + G)) : High P n J ∨ High P n G := by
  induction n generalizing J G with
  | zero =>
    by_cases hj : J = 0
    · rw [hj, zero_add] at h
      exact Or.inr h
    · exact Or.inl hj
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := h
    rw [D_add] at ht
    rcases ih ht with hf | hf
    · exact Or.inl ⟨x, hx, hf⟩
    · exact Or.inr ⟨x, hx, hf⟩

private theorem replace_dir (h : High P n (D u J)) (hl : ¬High P n (D (u + v) J)) :
    High P n (D v J) := by
  have eq : D u J = D v J + D (u + v) J + D v (D (u + v) J) := by
    rw [← D_add_dir, add_comm u v, ← add_assoc, dup, zero_add]
  rw [eq] at h
  rcases h.of_add with h1 | h1
  · exact h1.of_add.resolve_right hl
  · exact (hl h1.of_diff).elim

private theorem drop_period (f : V m →ₗ[K] K) (hx : u ∈ P) (hf : f u = 1)
    (h : High P n J) (hp : D u J = 0) : High (P ⊓ LinearMap.ker f) n J := by
  induction n generalizing J with
  | zero => exact h.nonzero
  | succ n ih =>
    obtain ⟨x, hx', ht⟩ := h
    have hd := ih ht (by rw [D_comm, hp, D_zero])
    rcases binary (f x) with h0 | h1
    · exact ⟨x, ⟨hx', LinearMap.mem_ker.mpr h0⟩, hd⟩
    · refine ⟨x + u, ⟨P.add_mem hx' hx, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
      · rw [map_add, h1, hf, dup]
      · rw [D_add_dir, hp, D_zero, add_zero, add_zero]
        exact hd

/-- A pivot is used at most once, since it becomes a period. -/
private theorem pivot (h : High P (n+1) J) (f : V m →ₗ[K] K) :
    High (P ⊓ LinearMap.ker f) (n+1) J ∨
    ∃ u ∈ P, f u = 1 ∧ High (P ⊓ LinearMap.ker f) n (D u J) := by
  induction n generalizing J with
  | zero =>
    obtain ⟨x, hx, ht⟩ := h
    rcases binary (f x) with h0 | h1
    · exact Or.inl ⟨x, ⟨hx, LinearMap.mem_ker.mpr h0⟩, ht.nonzero⟩
    · exact Or.inr ⟨x, hx, h1, ht.nonzero⟩
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := h
    rcases binary (f x) with h0 | h1
    · have hmem : x ∈ P ⊓ LinearMap.ker f := ⟨hx, LinearMap.mem_ker.mpr h0⟩
      rcases ih ht with ha | ⟨y, hy, hfy, hb⟩
      · exact Or.inl ⟨x, hmem, ha⟩
      · rw [D_comm] at hb
        exact Or.inr ⟨y, hy, hfy, x, hmem, hb⟩
    · exact Or.inr ⟨x, hx, h1, ht.drop_period f hx h1 (D_self x J)⟩

/-- Differentiate a slice supported inside `B` in a new direction. The
support stays inside the enlarged subspace and the peak survives. -/
private theorem from_support (a : V m) (B : Submodule K (V m))
    (hd : finrank K B + n ≤ finrank K P) (hne : J a ≠ 0)
    (hz : ∀ p ∈ P, p ∉ B → J (a + p) = 0) : High P n J := by
  induction n generalizing J B with
  | zero =>
    intro h
    exact hne (congrFun h a)
  | succ n ih =>
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ P, x ∉ B := by
      by_contra! h
      have hle : P ≤ B := fun x hx => h x hx
      have := Submodule.finrank_mono hle
      omega
    let M := B ⊔ Submodule.span K {x}
    have hbm : B ≤ M := le_sup_left
    have hxm : x ∈ M := (le_sup_right : Submodule.span K {x} ≤ M)
      (Submodule.subset_span (Set.mem_singleton x))
    refine ⟨x, hx, ih M ?_ ?_ ?_⟩
    · unfold M
      rw [Submodule.finrank_sup_span_singleton hx']
      omega
    · rwa [D, hz x hx hx', add_zero]
    · intro p hp hp'
      have hpx : p + x ∉ B := fun h => hp' (undo p x ▸ M.add_mem (hbm h) hxm)
      rw [D, hz p hp (fun h => hp' (hbm h)), add_assoc, hz _ (P.add_mem hp hx) hpx, zero_add]

theorem of_spike (hd : n ≤ finrank K P) (a : V m) (hne : J a ≠ 0)
    (hz : ∀ p ∈ P, p ≠ 0 → J (a + p) = 0) : High P n J := by
  apply from_support a ⊥ _ hne
  · simpa only [Submodule.mem_bot] using hz
  · simpa using hd

end High

/-! ## Elimination in gate order -/

private def tailSpace (m k : ℕ) : Submodule K (V m) where
  carrier := {z | ∀ j : Fin m, j.val < k → z j = 0}
  zero_mem' := by intro j _; rfl
  add_mem' := by intro x y hx hy j hj; rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' := by intro c x hx j hj; rw [Pi.smul_apply, hx j hj, smul_zero]

private def pin (i : Fin m) (b : Bool) : V m →ₗ[K] K where
  toFun z := z i b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tail_step (i : Fin m) (H : Submodule K (V m)) :
    H ⊓ tailSpace m i.val ⊓ LinearMap.ker (pin i false) ⊓ LinearMap.ker (pin i true) =
      H ⊓ tailSpace m (i.val + 1) := by
  ext z
  change (((z ∈ H ∧ z ∈ tailSpace m i.val) ∧ z i false = 0) ∧ z i true = 0) ↔ _
  constructor
  · rintro ⟨⟨⟨hh, ht⟩, h0⟩, h1⟩
    refine ⟨hh, ?_⟩
    intro j hj
    by_cases h : j = i
    · subst j; funext b; cases b <;> assumption
    · exact ht j (by omega)
  · rintro ⟨hh, ht⟩
    have h := ht i (Nat.lt_succ_self _)
    exact ⟨⟨⟨hh, fun j hj => ht j (by omega)⟩, congrFun h false⟩, congrFun h true⟩

private theorem tail_end {k : ℕ} (hk : m ≤ k) {z : V m} (hz : z ∈ tailSpace m k) : z = 0 := by
  funext i
  exact hz i (by omega)

private theorem clear_pin {i : Fin m} (b : Bool) (hx : u ∈ tailSpace m i.val)
    (hy : u i = e i b i) : u + e i b ∈ tailSpace m (i.val + 1) := by
  intro j hj
  rw [Pi.add_apply]
  by_cases he : j = i
  · subst j; rw [hy, dup]
  · rw [hx j (by omega), zero_add]
    funext c
    simp [e, he]

private theorem lift_tail {i : Fin m} (ht : tailSpace m (i.val+1) ≤ H)
    (hx : u ∈ H ⊓ tailSpace m i.val) (hy : v ∈ H ⊓ tailSpace m i.val)
    (hu : u + e i false ∈ tailSpace m (i.val+1))
    (hv : v + e i true ∈ tailSpace m (i.val+1)) : tailSpace m i.val ≤ H := by
  have h0 : e i false ∈ H := by
    simpa only [← add_assoc, dup, zero_add] using H.add_mem hx.1 (ht hu)
  have h1 : e i true ∈ H := by
    simpa only [← add_assoc, dup, zero_add] using H.add_mem hy.1 (ht hv)
  intro z hz
  let r := z i false • e i false + z i true • e i true
  have hr : r ∈ H := H.add_mem (H.smul_mem _ h0) (H.smul_mem _ h1)
  have hzr : z + r ∈ tailSpace m (i.val+1) := by
    intro j hj
    rw [Pi.add_apply]
    by_cases he : j = i
    · subst j
      funext b
      cases b <;> simp [r, e, dup]
    · rw [hz j (by omega), zero_add]
      funext b
      simp [r, e, he]
  simpa only [undo] using H.add_mem (ht hzr) hr

variable {C : Circuit m W}

private def GateLaw (C : Circuit m W) (c : Fin m → W) (J : V m → W) : Prop :=
  ∀ i, D (e i false) (D (e i true) J) = D (C.column i) J + (fun _ => c i)

private theorem GateLaw.diff {c : Fin m → W} (h : GateLaw C c J) (x : V m) :
    GateLaw C 0 (D x J) := by
  intro i
  rw [D_comm (e i true) x, D_comm (e i false) x, h, D_add, D_const, D_comm x]
  rfl

/-- Select two pivots at this gate. Terms missing either pivot would give
an order `n+1` difference of a derivative using only the shorter tail. -/
private theorem two_pivots (i : Fin m)
    (hd : ∀ x, ¬High (tailSpace m (i.val+1)) (n+1) (D x J))
    (h : High (H ⊓ tailSpace m i.val) (n+2) J) :
    (tailSpace m (i.val+1) ≤ H → tailSpace m i.val ≤ H) ∧
    High (H ⊓ tailSpace m (i.val+1)) n (D (e i false) (D (e i true) J)) := by
  let L := tailSpace m (i.val+1)
  rcases h.pivot (pin i false) with h0 | ⟨x, hx, hx0, h0⟩
  · rcases h0.pivot (pin i true) with h1 | ⟨y, _, _, h1⟩
    · rw [tail_step] at h1
      obtain ⟨z, _, hz⟩ := h1
      exact (hd z (hz.mono inf_le_right)).elim
    · rw [tail_step] at h1
      exact (hd y (h1.mono inf_le_right)).elim
  rcases h0.pivot (pin i true) with h1 | ⟨y, ⟨hy, hy0⟩, hy1, h1⟩
  · rw [tail_step] at h1
    exact (hd x (h1.mono inf_le_right)).elim
  rw [tail_step, D_comm] at h1
  change x i false = 1 at hx0
  change y i false = 0 at hy0
  change y i true = 1 at hy1
  obtain ⟨u, hu, hu0, hu1, huD⟩ : ∃ u ∈ H ⊓ tailSpace m i.val,
      u i false = 1 ∧ u i true = 0 ∧ High (H ⊓ L) n (D u (D y J)) := by
    rcases binary (x i true) with hxt | hxt
    · exact ⟨x, hx, hx0, hxt, h1⟩
    · refine ⟨x+y, (H ⊓ tailSpace m i.val).add_mem hx hy, ?_, ?_, ?_⟩
      · simp [hx0, hy0]
      · simp [hxt, hy1, dup]
      · rw [D_add_dir, D_self, D_zero, add_zero, add_zero]
        exact h1
  have huf : u + e i false ∈ L := clear_pin false hu.2 (by
    funext b; cases b <;> simp [e, hu0, hu1])
  have hyt : y + e i true ∈ L := clear_pin true hy.2 (by
    funext b; cases b <;> simp [e, hy0, hy1])
  refine ⟨fun ht => lift_tail ht hu hy huf hyt, ?_⟩
  have h2 : High (H ⊓ L) n (D (e i false) (D y J)) :=
    huD.replace_dir fun hh => hd y ⟨_, huf, hh.mono inf_le_right⟩
  rw [D_comm] at h2
  rw [D_comm]
  exact h2.replace_dir fun hh => hd (e i false) ⟨_, hyt, hh.mono inf_le_right⟩

/-- Simultaneously prove the homogeneous degree bound and the generation
criterion. The derivative of any gate law has zero direct coefficients. -/
private theorem sharp_tail (n k : ℕ) (hk : k + n = m) {c : Fin m → W}
    (law : GateLaw C c J) (cols : ∀ i, C.column i ∈ H)
    (h : High (H ⊓ tailSpace m k) (n+1) J) :
    (∃ i, c i ≠ 0) ∧ tailSpace m k ≤ H := by
  induction n generalizing k c J H with
  | zero =>
    obtain ⟨z, hz, ht⟩ := h
    have he := tail_end (by omega : m ≤ k) hz.2
    exact (ht.nonzero (by rw [he]; funext w; simp [D, dup])).elim
  | succ n ih =>
    let i : Fin m := ⟨k, by omega⟩
    have hd (x : V m) : ¬High (tailSpace m (k+1)) (n+1) (D x J) := by
      intro hx
      have htop : High (⊤ ⊓ tailSpace m (k+1)) (n+1) (D x J) := by rwa [top_inf_eq]
      obtain ⟨j, hj⟩ := (ih (k+1) (by omega) (law.diff x) (fun _ => Submodule.mem_top) htop).1
      exact hj rfl
    obtain ⟨hlift, hp⟩ := two_pivots (H := H) (n := n) i hd h
    rw [law] at hp
    suffices h' : (∃ j, c j ≠ 0) ∧ tailSpace m (k+1) ≤ H from ⟨h'.1, hlift h'.2⟩
    rcases hp.of_add with hc | hc
    · have hi : C.column i ∈ tailSpace m (k+1) := by
        intro j hj
        exact C.column_zero i j (Nat.le_of_lt_succ hj)
      exact ih (k+1) (by omega) law cols ⟨C.column i, ⟨cols i, hi⟩, hc⟩
    · cases n with
      | zero =>
        refine ⟨⟨i, fun h0 => hc.nonzero (by rw [h0]; rfl)⟩, ?_⟩
        intro z hz
        rw [tail_end (by omega : m ≤ k+1) hz]
        exact H.zero_mem
      | succ n => exact (High.no_const _ hc).elim

/-! ## Degree bounds and the even sum of translates -/

private theorem tail_zero (m : ℕ) : tailSpace m 0 = ⊤ := by
  apply top_unique
  intro z _ j hj
  omega

private theorem no_homogeneous_top (law : GateLaw C 0 J) : ¬High P (m+1) J := by
  intro h
  have ht : High (⊤ ⊓ tailSpace m 0) (m+1) J := by
    rw [tail_zero, inf_top_eq]
    exact h.mono le_top
  obtain ⟨i, hi⟩ := (sharp_tail m 0 (by omega) law (fun _ => Submodule.mem_top) ht).1
  exact hi rfl

/-- Degree at most `m+1`, in the finite-difference sense. -/
theorem Circuit.gamma_degree (C : Circuit m W) (P : Submodule K (V m)) :
    ¬High P (m+2) C.Gamma := by
  rintro ⟨v, _, hv⟩
  have law : GateLaw C C.coeff C.Gamma := C.gate_diff_fun
  exact no_homogeneous_top (law.diff v) hv

variable {A : Type*} {s : A → V m} {b : A → W} {Q : Finset A}

/-- Degree at most `m` after an even probe. -/
theorem Circuit.probe_degree (C : Circuit m W) (s : A → V m) (b : A → W)
    (he : Even Q.card) (P : Submodule K (V m)) : ¬High P (m+1) (C.F s b Q) := by
  apply no_homogeneous_top (C := C)
  intro i
  rw [C.F_gate_diff s b he]
  exact (add_zero _).symm

private theorem excess (s : A → V m) (Q : Finset A)
    (h : ∀ x y, ¬High P n (D x (D y J))) :
    ¬High P n ((∑ p ∈ Q, D (s p) J) + D (∑ p ∈ Q, s p) J) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro ht
    apply ht.nonzero
    rw [Finset.sum_empty, Finset.sum_empty, zero_add]
    funext z
    simp [D, dup]
  | @insert p Q hp ih =>
    intro ht
    rw [Finset.sum_insert hp, Finset.sum_insert hp, D_add_dir,
      add_assoc (D (s p) J) (D (∑ p ∈ Q, s p) J), add_add_add_comm, dup, zero_add,
      ← add_assoc] at ht
    exact h _ _ (ht.of_add.resolve_left ih)

private theorem strip_const {c : W} (hn : 0 < n) (h : High P n ((fun _ => c) + J)) :
    High P n J := by
  cases n with
  | zero => omega
  | succ n => exact h.of_add.resolve_left (High.no_const c)

private theorem at_sum (C : Circuit m W) (s : A → V m) (he : Even Q.card)
    (hs : High P m (S s Q C.Gamma)) : High P m (D (∑ p ∈ Q, s p) C.Gamma) := by
  have law : GateLaw C C.coeff C.Gamma := C.gate_diff_fun
  have low (x y : V m) : ¬High P m (D x (D y C.Gamma)) := by
    intro h
    exact no_homogeneous_top (P := ⊤) (law.diff y) ⟨x, Submodule.mem_top, h.mono le_top⟩
  have hl := excess s Q low
  have eq : (∑ p ∈ Q, D (s p) C.Gamma) = S s Q C.Gamma := by
    change (∑ p ∈ Q, (C.Gamma + T (s p) C.Gamma)) = S s Q C.Gamma
    rw [Finset.sum_add_distrib, Finset.sum_const]
    obtain ⟨k, hk⟩ := he
    rw [hk, add_nsmul, dup, zero_add]
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [eq] at hl
  let d := D (∑ p ∈ Q, s p) C.Gamma
  have hh : High P m (S s Q C.Gamma + d + d) := by rwa [undo]
  exact hh.of_add.resolve_left hl

/-- The geometric hypothesis used by `Circuit.period_of_slice` and the
interpolation theorems follows from the spike itself. No rank hypothesis,
ambient nonvanishing derivative, or injective restriction is assumed. -/
theorem Circuit.generates_of_spike (C : Circuit m W) (s : A → V m) (b : A → W)
    (hm : 0 < m) (he : Even Q.card) (hd : m ≤ finrank K P)
    (a : V m) (hne : C.F s b Q a ≠ 0) (hz : ∀ p ∈ P, p ≠ 0 → C.F s b Q (a + p) = 0) :
    C.Generates s Q P := by
  have hF := High.of_spike hd a hne hz
  unfold F at hF
  have hD := at_sum C s he (strip_const hm hF)
  let H := P ⊔ Submodule.span K (Set.range C.column) ⊔ Submodule.span K {∑ p ∈ Q, s p}
  have hp : P ≤ H := le_sup_left.trans le_sup_left
  have hc : Submodule.span K (Set.range C.column) ≤ H := le_sup_right.trans le_sup_left
  have ha : Submodule.span K {∑ p ∈ Q, s p} ≤ H := le_sup_right
  have hcols (i : Fin m) : C.column i ∈ H := hc (Submodule.subset_span ⟨i, rfl⟩)
  have ht : High (H ⊓ tailSpace m 0) (m+1) C.Gamma := by
    rw [tail_zero, inf_top_eq]
    exact ⟨_, ha (Submodule.subset_span (Set.mem_singleton _)), hD.mono hp⟩
  have law : GateLaw C C.coeff C.Gamma := C.gate_diff_fun
  have hle := (sharp_tail m 0 (by omega) law hcols ht).2
  rw [tail_zero] at hle
  exact top_unique hle

/-! ## The direct sum and the full extension statement -/

private theorem last_column_bound (C : Circuit m W) (hm : 0 < m) :
    finrank K (LinearMap.range C.B) + 1 ≤ m := by
  let i : Fin m := ⟨m - 1, by omega⟩
  have hk : unitGate i ∈ LinearMap.ker C.B := by
    apply LinearMap.mem_ker.mpr
    funext j
    exact C.column_zero i j (by change j.val ≤ m - 1; omega)
  have hk1 : 1 ≤ finrank K (LinearMap.ker C.B) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    rw [he, Submodule.mem_bot] at hk
    have hf := congrFun hk i
    simp [unitGate] at hf
  have hr := C.B.finrank_range_add_finrank_ker
  have hdim : finrank K (Gates m) = m := by simp [Gates, Module.finrank_pi]
  rw [hdim] at hr
  omega

private theorem direct_sum (C : Circuit m W) (hm : 0 < m) (hd : finrank K P = m)
    (hg : C.Generates s Q P) :
    let B := LinearMap.range C.B
    let L := Submodule.span K {∑ p ∈ Q, s p}
    finrank K B + 1 = m ∧ finrank K L = 1 ∧ Disjoint B L ∧ IsCompl P (B ⊔ L) := by
  intro B L
  have hB : Submodule.span K (Set.range C.column) ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨unitGate i, rfl⟩
  have htop : P ⊔ (B ⊔ L) = ⊤ := by
    apply top_unique
    unfold Circuit.Generates at hg
    rw [← hg, ← sup_assoc]
    exact sup_le_sup (sup_le_sup le_rfl hB) le_rfl
  have hb : finrank K B + 1 ≤ m := last_column_bound C hm
  have hl : finrank K L ≤ 1 := finrank_span_le_card ({∑ p ∈ Q, s p} : Set (V m))
  have hv : finrank K (V m) = m * 2 := by
    rw [Module.finrank_pi_fintype K (M := fun _ : Fin m => Bool → K)]
    simp [Module.finrank_pi]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq B L
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P (B ⊔ L)
  rw [htop, finrank_top, hv, hd] at h2
  refine ⟨by omega, by omega, ?_, ⟨?_, codisjoint_iff.mpr htop⟩⟩
  · exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))
  · exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))

/-- All conclusions concern the formal functions. The peak is `a`, whereas
`period` allows any other translate `z + P` as its test slice. -/
structure Extension (C : Circuit m W) (s : A → V m) (b : A → W) (Q : Finset A)
    (P : Submodule K (V m)) (a : V m) : Prop where
  rank : finrank K (LinearMap.range C.B) + 1 = m
  shiftRank : finrank K (Submodule.span K {∑ p ∈ Q, s p}) = 1
  independent : Disjoint (LinearMap.range C.B) (Submodule.span K {∑ p ∈ Q, s p})
  splitting : IsCompl P (LinearMap.range C.B ⊔ Submodule.span K {∑ p ∈ Q, s p})
  image : ∀ z, C.F s b Q z = 0 ∨ C.F s b Q z = C.F s b Q a
  period : ∀ z u, (∀ p ∈ P, D u (C.F s b Q) (z + p) = 0) → D u (C.F s b Q) = 0
  second : ∀ v w, D v (C.F s b Q) = 0 → D w (C.F s b Q) = 0 → D v (D w C.Gamma) = 0
  mixed : ∀ w, D w (C.F s b Q) = 0 → ∀ t z,
    D t (D w C.Gamma) z = 0 ∨ D t (D w C.Gamma) z = C.F s b Q a

/-- Extension at equality, with the affine slice based at its unique peak. -/
theorem Circuit.extension_at_equality (C : Circuit m W) (s : A → V m) (b : A → W)
    (hm : 0 < m) (he : Even Q.card) (hd : finrank K P = m)
    (a : V m) (hne : C.F s b Q a ≠ 0) (hz : ∀ p ∈ P, p ≠ 0 → C.F s b Q (a + p) = 0) :
    Extension C s b Q P a := by
  have hg := C.generates_of_spike s b hm he hd.ge a hne hz
  obtain ⟨h1, h2, h3, h4⟩ := direct_sum C hm hd hg
  exact ⟨h1, h2, h3, h4, (C.F_solution s b he).image_of_slice he hg a hne hz,
    C.period_of_slice s b he hg, C.gamma_of_periods s b he hg a hne hz,
    C.gamma_mixed s b he hg a hne hz⟩

end PNP.EqualityExtension
