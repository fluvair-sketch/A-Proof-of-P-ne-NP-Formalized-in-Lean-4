import WalshEndpoint
import Complexitylib.Classes.P.StringAccess

/-! # Genuine native examples, without any collapse hypothesis

One fixed complete level reads the first bit of an arbitrary prefix. On one
family of actual selector boards it therefore protects the real character,
although the trace supplies a different, arbitrarily low energy character.
This is a control for the selection argument, not a decision procedure for SAT.
-/
namespace Protected
open GateSelf WalshCube TraceSum FiberEnergy JoinedMenu NativeSelector
open PNP LivePairs Complexity
open PNP.TriangleSimulation (CapturedAt signature_finite)
open scoped Classical
noncomputable section

def marker : Complexity.Language := {w | (Complexity.pairSnd w)[0]?.getD false = true}

theorem marker_P : marker ∈ Complexity.P := by
  apply FPPred.mem_P
  exact FPPred.getBit pairSnd_mem_FP (UnaryFn.length (constFn_mem_FP []))

def active (r : ℕ) : Vec (r+1) := Pi.single 0 1

theorem nonzero (r : ℕ) : active r ≠ 0 := by
  intro e
  have h := congrFun e 0
  simp [active] at h

theorem coordinate {r : ℕ} (v : Vec (r+1)) : WalshCube.dot (active r) v = v 0 := by
  simp [WalshCube.dot,active,Pi.single_apply]

def panel (r : ℕ) (x : List Bool) : Board (r+1) := fun v b => (x,addr v b)

theorem visible (r : ℕ) (x : List Bool) (v : Vec (r+1)) (t : Bool) :
    pair x (addr v t) ∈ marker ↔ WalshCube.dot (active r) v ≠ 0 := by
  have casesF : ∀ b : F, b = 1 ↔ b ≠ 0 := by decide
  simp [marker,pairSnd_pair,addr_bits,SolverImage.mask,List.ofFn_succ,coordinate,casesF]

theorem board (r : ℕ) : ∃ x, Fits (panel r x) (active r) := by
  obtain ⟨x,h⟩ := compile ({active r} : Finset (Vec (r+1)))
  refine ⟨x,fun v b => ?_⟩
  exact (h v b).trans (by simp [listens])

theorem captured : ∃ K, ∀ k ≥ K, ∀ r x,
    energy (observe (view k) (panel r x)) (active r) = 1 := by
  obtain ⟨K,cap⟩ := ClockBridge.captured_of_mem_P_of_sweep ClockBridge.markedSweep marker_P
  refine ⟨K,fun k le r x => (unit_iff _ _).mpr ?_⟩
  intro v w e
  have eq := (cap.mono le).constant_on_types (u:=pair x (addr v false))
    (v:=pair x (addr w false)) (congrArg Prod.fst e)
  have equiv : (pair x (addr v false) ∈ marker ↔ pair x (addr w false) ∈ marker) := by
    simpa only [decide_eq_decide] using eq
  have a := (visible r x v false).symm.trans (equiv.trans (visible r x w false))
  have c : WalshCube.dot (active r) v = 0 ↔ WalshCube.dot (active r) w = 0 := not_iff_not.mp a
  simp only [chi,c]

theorem alphabet (k : ℕ) : ∃ N, ∀ r (q : Board r), (classes (observe (view k) q)).card ≤ N := by
  obtain ⟨L,h⟩ := signature_finite k
  let C := L.toFinset ×ˢ L.toFinset
  refine ⟨C.card,fun r q => Finset.card_le_card ?_⟩
  intro z hz
  have origin {Y : Type} (W : Vec r → Y) {y : Y} (hy : y ∈ classes W) : ∃ v, W v = y := by
    obtain ⟨v,hv⟩ := occupied W hy
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  obtain ⟨v,rfl⟩ := origin _ hz
  exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (h _),List.mem_toFinset.mpr (h _)⟩

theorem big (r : ℕ) : r+1 < Fintype.card (Vec (r+1)) := by
  rw [show Fintype.card (Vec (r+1)) = 2^(r+1) by
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,F,ZMod.card]]
  exact Nat.lt_two_pow_self

/-- At arbitrarily large widths, a low-energy nonzero index exists on the
very board whose real nonzero index has unit energy. K is independent of r. -/
theorem coexist : ∃ K : ℕ, ∀ k ≥ K, ∀ N : ℕ, ∃ (r : ℕ) (x : List Bool),
    N ≤ r ∧ Fits (panel r x) (active r) ∧
    energy (observe (view k) (panel r x)) (active r) = 1 ∧
    ∃ b, b ≠ 0 ∧ energy (observe (view k) (panel r x)) b < 1 ∧ b ≠ active r := by
  obtain ⟨K,h⟩ := captured
  refine ⟨K,?_⟩
  intro k le N
  obtain ⟨B,hB⟩ := alphabet k
  let r := N+B
  obtain ⟨x,hx⟩ := board r
  have bound := hB _ (panel r x)
  have v := big r
  have few : (classes (observe (view k) (panel r x))).card < Fintype.card (Vec (r+1)) := by
    unfold r at *
    omega
  obtain ⟨u,hu,e⟩ := small _ few
  refine ⟨r,x,by unfold r;omega,hx,h k le r x,u,hu,e,?_⟩
  intro he
  rw [he,h k le] at e
  exact lt_irrefl _ e

/-- Even replacing the strict threshold 1 by an arbitrarily small target
cannot make the low-energy index coincide with this active index. -/
theorem arbitrarily_low : ∃ K : ℕ, ∀ k ≥ K, ∀ N L : ℕ, ∃ (r : ℕ) (x : List Bool),
    N ≤ r ∧ Fits (panel r x) (active r) ∧
    energy (observe (view k) (panel r x)) (active r) = 1 ∧
    ∃ b, b ≠ 0 ∧ ((L : ℚ)+1)*energy (observe (view k) (panel r x)) b < 1 ∧ b ≠ active r := by
  obtain ⟨K,h⟩ := captured
  refine ⟨K,?_⟩
  intro k le N L
  obtain ⟨B,hB⟩ := alphabet k
  let r := N + (L+1)*B
  obtain ⟨x,hx⟩ := board r
  let W := observe (view k) (panel r x)
  have count : (classes W).card ≤ B := hB _ (panel r x)
  have v := big r
  have size : 1 < Fintype.card (Vec (r+1)) := by omega
  obtain ⟨u,hu,weak⟩ := averaging W size
  have pos : 0 < (Fintype.card (Vec (r+1)) : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr size)
  have bigger : (L+1)*(classes W).card + 1 < Fintype.card (Vec (r+1)) := by
    have base := Nat.mul_le_mul_left (L+1) count
    unfold r at *
    omega
  have strict : ((L : ℚ)+1)*((classes W).card : ℚ)+1 < (Fintype.card (Vec (r+1)) : ℚ) := by
    exact_mod_cast bigger
  have lp : 0 ≤ (L : ℚ) := Nat.cast_nonneg _
  have e : ((L : ℚ)+1)*energy W u < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left weak (by linarith only [lp]))
    rw [← mul_div_assoc,div_lt_one pos]
    linarith only [strict,lp]
  refine ⟨r,x,by unfold r;omega,hx,h k le r x,u,hu,e,?_⟩
  intro hu'
  have full : energy W u = 1 := hu' ▸ h k le r x
  rw [full] at e
  linarith only [lp,e]
end
end Protected
