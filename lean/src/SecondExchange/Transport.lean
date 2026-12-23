import CauchyTime

/-! The slot mask is fixed before existential projection. No XOR over
witnesses is used. A sole live slot can have many witnesses. -/
namespace SecondExchange
open Weave.OddCube Weave.Cauchy
open LivePairs FixedTests CheckedMenu TimeLimit OneStream Filter
open scoped Classical
noncomputable section

def projected (q : Query) (a : Board 7) (r : Filling) : Bool :=
  decide (∃ j : Corner, r j = true ∧ yes (q.1,a (e j)))

def transport (q : Query) (B : Panel 7) (r : Filling) : Filling :=
  fun i => projected q (B (e i)) r

/-- All 256 slot masks cross the same panel, including the K15 mask. -/
theorem transport_id (q : Query) (B : Panel 7) (h : Realizes q B) :
    transport q B = id := by
  funext r i
  apply Bool.eq_iff_iff.mpr
  change projected q (B (e i)) r = true ↔ r i = true
  rw [projected, decide_eq_true_eq]
  constructor
  · rintro ⟨j,one,live⟩
    have eq := e.injective (((h (e i)).2 (e j)).mp live)
    exact eq ▸ one
  · exact fun one => ⟨i,one,((h (e i)).2 (e i)).mpr rfl⟩

theorem crosses (q : Query) (B : Panel 7) (h : Realizes q B) (f r : Filling) :
    CauchyDrop.kernel f (transport q B r) = CauchyDrop.kernel f r ∧
    encode (transport q B r) = encode r := by
  rw [transport_id q B h]; exact ⟨rfl,rfl⟩

theorem exact_one (q : Query) (B : Panel 7) (h : Realizes q B) (x y z : Bool) :
    K15Code.read13b (half (transport q B K15Code.f) (K15Code.name x y z)) = true ↔
      K15Code.bit x + K15Code.bit y + K15Code.bit z = 1 := by
  rw [transport_id q B h]
  exact K15Code.exact _ _ _

/-- A row index is a proof-side coordinate. It is not an extra public bit.
The report includes the entire starting query and all eight prefix words. -/
theorem readable_iff {q : Query} {B : Panel 7} {k : ℕ} (sq : Square k q B) (r : Filling) :
    (∃ d : List ℕ → Bool, ∀ i, d (obs k (packed q) (B (e i))) = transport q B r i) ↔
      ∃ b, ∀ i, r i = b := by
  rw [transport_id q B sq.1]
  constructor
  · rintro ⟨d,works⟩
    exact ⟨d (obs k (packed q) (B none)), fun i =>
      (works i).symm.trans (congrArg d (sq.2.1 (e i) none))⟩
  · rintro ⟨b,fixed⟩
    exact ⟨fun _ => b,fun i => (fixed i).symm⟩

theorem k15_varies : ¬∃ b, ∀ i, K15Code.f i = b := by
  rintro ⟨b,h⟩
  have clash := (h (K15Code.name true false false)).trans (h (K15Code.name false false false)).symm
  exact Bool.false_ne_true clash.symm

/-- A P test on this promise suffices for a full FP solver. No answer
is prescribed when zero or multiple slots are live. -/
theorem solve_from_tag (r : Filling) (varies : ¬∃ b, ∀ i, r i = b)
    (L : Complexity.Language) (poly : L ∈ Complexity.P)
    (reads : ∀ (q : Query) (a : Board 7), Legal q a → Function.Injective a →
      (∃ i, sole q a i) → (wire (packed q) a ∈ L ↔ projected q a r = true)) :
    ∃ f : Program, solves f := by
  obtain ⟨k,d,works⟩ := (test_iff L).mp poly
  obtain ⟨f,force⟩ := finite_square (m:=7) (by decide) k
  refine ⟨f, fun q live => ?_⟩
  by_contra bad
  obtain ⟨B,sq⟩ := force q live bad
  apply varies
  apply (readable_iff sq r).mp
  refine ⟨d,fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold obs
  rw [works, decide_eq_true_eq]
  exact reads _ _ (sq.1 (e i)).1 (sq.2.2.1 (e i)) ⟨_, (sq.1 (e i)).2⟩

/-- The remaining existence claim, made explicit. A delayed change on
one fixed finite instance does not supply arbitrary delays. -/
theorem unbounded_iff {A : Query → Panel 7} (w : Weaves A)
    {M : Menus} (c : cofinal M) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ N, ∃ q, value A M q N = 0 ∧ ∀ᶠ t in atTop, value A M q t = 1 := by
  constructor
  · intro src N
    obtain ⟨u,h⟩ := (DefectStream.unconditional_iff c).mpr src
    obtain ⟨off,on⟩ := two_orders w c h
    exact ((off N).and on).exists
  · intro slow
    apply CheckedMenu.r1.mpr
    intro f
    by_contra! wins
    obtain ⟨N,cover⟩ := c {f}
    have exactAt (t : ℕ) (ge : t ≥ N) (q : Query) : q ∈ hit M t ↔ yes q := by
      constructor
      · intro e
        obtain ⟨g,_,ok⟩ := (hit_iff _ _ _).mp e
        exact sound g q ok
      · exact fun live missAll => cover t ge q missAll f (by simp) (wins q live)
    obtain ⟨q,off,on⟩ := slow N
    obtain ⟨t,ge,one⟩ := ((eventually_ge_atTop N).and on).exists
    have same : returned M N q (A q) = returned M t q (A q) := by
      funext i j
      exact decide_eq_decide.mpr ((exactAt N le_rfl _).trans (exactAt t ge _).symm)
    unfold value at off one
    rw [same,one] at off
    contradiction

end
end SecondExchange

#print axioms SecondExchange.transport_id
#print axioms SecondExchange.crosses
#print axioms SecondExchange.exact_one
#print axioms SecondExchange.readable_iff
#print axioms SecondExchange.k15_varies
#print axioms SecondExchange.solve_from_tag
#print axioms SecondExchange.unbounded_iff
