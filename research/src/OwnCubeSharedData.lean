import OwnCubeQuarterData
import OwnCubeLocal
import OwnCubeMarginRate

/-! One common set of payloads for all selected codes on a fixed core.
    The row function is fixed before the candidate list or read set. -/
namespace CoastlineQ.Own.Cube.Shared
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Coast.Native (words)
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section

variable {k n : ℕ} {A : TM k} {s c r v : W} {x y : Qualified A}
    {T C V : Finset W} {row : W → W} {I : Finset ℕ}

structure Pool (A : TM k) (n : ℕ) (s : W) (x : Qualified A) (T : Finset W) (row : W → W)
    (I : Finset ℕ) (C V : Finset W) : Prop where
  page : Shore.page A x.val=Cylinder.code A s
  core : Core (Cylinder.code A s) T
  sub : V⊆words n
  center : s∈V
  count : 2^(n-I.card-2*C.card)≤V.card
  fixed : ∀ v∈V, ∀ i∈I, v[i]?=s[i]?
  pick : ∀ c∈C, row c∈T
  actual : ∀ v∈V, ∃ y : Qualified A, 0<y.val ∧ Shore.page A y.val=Cylinder.code A v ∧
    Migrate.Same A x.val y.val
  each : ∀ v∈V, ∀ c∈C, Quarter.Refused A (Cylinder.code A s) c (row c) (Cylinder.code A v)

def Stage (A : TM k) (n : ℕ) (budget : ℕ → ℕ → Prop) :=
  Quarter.All A n ∧ ∀ s∈words n, ∀ x : Qualified A, Shore.page A x.val=Cylinder.code A s →
    ∀ T : Finset W, Core (Cylinder.code A s) T → ∃ row : W → W,
    ∀ (I : Finset ℕ) (C : Finset W),
      (∀ c∈C, budget (Cylinder.code A s).length c.length) → ∃ V, Pool A n s x T row I C V

theorem checked (page : Shore.page A x.val=Cylinder.code A s)
    (there : Shore.page A y.val=Cylinder.code A v) (same : Migrate.Same A x.val y.val)
    (typed : r.length=Shore.width (Cylinder.code A s))
    (fee : c.length≤(Cylinder.code A s).length^3) (miss : ¬demand (Shore.page A y.val) c r) :
    Quarter.Refused A (Cylinder.code A s) c r (Cylinder.code A v) := by
  have dom : Shore.page A y.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A y.val
  rw [←page] at typed fee
  rw [←page,←there]
  exact ⟨⟨y,rfl⟩,same,typed.trans (Migrate.fields A same).2.2,
    fee.trans_eq (congrArg (fun m : ℕ => m^3) same),miss,
    fun ok => miss ((Shore.applies ..).mpr ⟨dom,ok⟩)⟩

theorem Pool.here (h : Pool A n s x T row I C V) (c : W) (hc : c∈C) :
    ¬demand (Cylinder.code A s) c (row c) := (h.each s h.center c hc).miss

/-- Even a family of additional persistent rejections uses no coordinates
    of the count. No finiteness, price or syntax condition on the extra
    pairs is needed for the two rejection statements. -/
theorem Pool.stays (h : Pool A n s x T row I C V)
    (known : Pinned.Stays A x.val c r) (v : W) (hv : v∈V) :
    ¬demand (Cylinder.code A v) c r ∧ Shore.rawTest (Cylinder.code A v) c r≠[true] := by
  obtain ⟨y,pos,there,same⟩ := h.actual v hv
  have miss := known y.val pos same
  have dom : Shore.page A y.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A y.val
  rw [←there]
  exact ⟨miss,fun ok => miss ((Shore.applies ..).mpr ⟨dom,ok⟩)⟩

theorem Pool.extra (h : Pool A n s x T row I C V) {D : Set (W × W)}
    (known : ∀ p∈D, Pinned.Stays A x.val p.1 p.2) :
    ∀ v∈V, ∀ p∈D, ¬demand (Cylinder.code A v) p.1 p.2 ∧
      Shore.rawTest (Cylinder.code A v) p.1 p.2≠[true] :=
  fun v hv p hp => h.stays (known p hp) v hv

theorem Pool.pages (h : Pool A n s x T row I C V) :
    ∃ D : Finset W, Cylinder.code A s∈D ∧ 2^(n-I.card-2*C.card)≤D.card ∧
      ∀ p∈D, (∃ y : Qualified A, Shore.page A y.val=p) ∧
        (Cylinder.code A s).length=p.length ∧
        ∀ c∈C, Quarter.Refused A (Cylinder.code A s) c (row c) p := by
  refine ⟨V.image (Cylinder.code A),Finset.mem_image_of_mem _ h.center,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (Cylinder.injective A)]
    exact h.count
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,_,there,same⟩ := h.actual v hv
  exact ⟨⟨y,there⟩,by rw [←h.page,←there];exact same,h.each v hv⟩

end
end CoastlineQ.Own.Cube.Shared
#print axioms CoastlineQ.Own.Cube.Shared.Pool.extra
#print axioms CoastlineQ.Own.Cube.Shared.Pool.pages
