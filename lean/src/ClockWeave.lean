import ClockMenu

/-! A quantitative bridge. The empty address is not a difficult live
root. Its timer is the timer of each LAST positive fibre. Above an
input-independent finite stage, EVERY last fibre supports the original
eight-row weave at the requested observation level and time horizon.
The panel selection is fixed before the schedule and before the instance. -/
namespace BarrierRoundTrip.Timing.Stage
open Complexity CheckedMenu LivePairs OneStream SecondExchange Filter
open Stars (W vertex live edge)
open Thread (Built ports allowed)
open scoped Classical
noncomputable section

def woven (A : Query → Panel 7) (M : Menus) (k N : ℕ) (q : Query) :=
  Square k q (A q) ∧
  total K15Code.f (truthRow q (A q))=1 ∧
  (∀ d, total K15Code.f (readRows q (A q) k d)=0) ∧
  (∀ t ≤ N, miss (M t) q ∧ value A M q t=0) ∧
  (∀ᶠ t in atTop, value A M q t=1) ∧
  transport q (A q)=id

variable {M : Menus} {A : Query → Panel 7}

theorem finite (w : Weaves A) (c : cofinal M) (k N : ℕ) :
    ∃ B ≥ N+1, ∀ x y, Built x y → B < (sweep c y).finish x →
      ∀ a, (sweep c y).last x a → woven A M k N (query y a) := by
  obtain ⟨f,force⟩ := w k (batch M (N+1))
  obtain ⟨j,cover⟩ := escape c {f}
  refine ⟨max (N+1) j,le_max_left _ _,fun x y b slow a l => ?_⟩
  have v := (b.2.1 _).mpr (allowed.mp l.1)
  have lateAt := (sweep c y).late_witness l j ((le_max_right _ _).trans_lt slow)
  have bad := cover y a v lateAt f (Finset.mem_singleton_self _)
  have yesQ := (active v).mpr l.2.1
  obtain ⟨off,sq,blind⟩ := force _ yesQ bad
  obtain ⟨kernel,readings⟩ := spatial _ _ _ sq
  refine ⟨sq,kernel,readings,fun t le => ?_,late c _ sq.1,transport_id _ _ sq.1⟩
  have sub := included (M:=M) (Nat.lt_succ_of_le le)
  exact ⟨fun p hp => off p (sub hp),early fun i r p hp => blind i r p (sub hp)⟩

/-- One genuine local contradiction. A decoder frozen at level k
cannot reconstruct the terminal kernel on a square forced by delay. -/
theorem impossible_read {q : Query} {k N : ℕ} (hit : woven A M k N q) :
    ¬ ∃ d, total K15Code.f (readRows q (A q) k d) =
      total K15Code.f (truthRow q (A q)) := by
  rintro ⟨d,e⟩
  rw [hit.2.2.1,hit.2.1] at e
  contradiction

def coupled (A : Query → Panel 7) (M : Menus) (c : cofinal M) (k N : ℕ)
    (x y : W) (b : Built x y) (h a : W) :=
  let S := sweep c y
  let R := S.run b
  let q := query y a
  Plain.spare y h ∧ h≠a ∧ S.last x a ∧
    (∀ i w, edge y a w → Plain.routed y a i i w) ∧
    start (R.weave h) = start (S.yes a) ∧
    R.defect h = S.yes a ∧
    (∀ t ≤ N, R.weave h t=false ∧ R.split h t=false ∧ value A M q t=0) ∧
    (∀ᶠ t in atTop, R.weave h t=true ∧ R.split h t=false ∧ value A M q t=1) ∧
    woven A M k N q

theorem join_last (c : cofinal M) {x y a h : W} {k N : ℕ} (b : Built x y)
    (u : Shores.hole y h) (l : (sweep c y).last x a)
    (slow : N < (sweep c y).finish x) (space : woven A M k N (query y a)) :
    coupled A M c k N x y b h a := by
  let S := sweep c y
  let R := S.run b
  obtain ⟨ne,literal,equal,timing⟩ := S.tied_to_last b u l
  have blank (t : ℕ) : R.split h t=false :=
    ((absent _).mp (S.marked_time b u).2.1) t
  have alarmAt (t : ℕ) : R.weave h t=S.yes a t := by
    have e := congrFun literal t
    change (R.weave h t ^^ R.split h t) = _ at e
    rwa [blank,Bool.xor_false] at e
  refine ⟨(Plain.spare_iff b.1 _).mpr u,Ne.symm ne,l,equal,timing,literal,?_,?_,space⟩
  · intro t le
    exact ⟨(alarmAt t).trans (S.late_witness l t (le.trans_lt slow)),blank t,
      (space.2.2.2.1 t le).2⟩
  · apply ((eventually_ge_atTop (S.finish x)).and space.2.2.2.2.1).mono
    intro t ok
    exact ⟨(alarmAt t).trans ((S.last_iff l t).mpr ok.1),blank t,ok.2⟩

theorem connect (w : Weaves A) (c : cofinal M) (k N : ℕ) :
    ∃ B ≥ N+1, ∀ x y (b : Built x y), B < (sweep c y).finish x →
      ∃ h, (∃ a, coupled A M c k N x y b h a) ∧
        (∀ a, (sweep c y).last x a → coupled A M c k N x y b h a) := by
  obtain ⟨B,le,force⟩ := finite w c k N
  refine ⟨B,le,fun x y b slow => ?_⟩
  obtain ⟨h,u,_⟩ := Thread.unique b
  have each (a : W) (l : (sweep c y).last x a) : coupled A M c k N x y b h a :=
    join_last c b u l ((Nat.lt_succ_self N).trans_le le |>.trans slow) (force x y b slow a l)
  obtain ⟨a,l⟩ := (sweep c y).latest b
  exact ⟨h,⟨a,each _ l⟩,each⟩

theorem late_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x))
    (w : Weaves A) (c : cofinal M) :
    (∀ k N, ∃ x h a, coupled A M c k N x (g x) (ok x) h a) ↔ P ≠ NP := by
  constructor
  · intro all
    apply (unbounded c fp ok).mp
    intro N
    obtain ⟨x,h,a,d⟩ := all 0 N
    have b := ok x
    have u := (Plain.spare_iff b.1 _).mp d.1
    have off := d.2.2.2.2.2.2.1 N le_rfl
    refine ⟨x,lt_of_not_ge fun le => ?_⟩
    have hit := ((sweep c (g x)).one_probe b u N).2.2.2.mpr
      (((sweep c (g x)).by_finish x N).mpr le)
    rw [Run.defect,mix,off.1,off.2.1] at hit
    contradiction
  · intro ne k N
    obtain ⟨B,_,force⟩ := connect w c k N
    obtain ⟨x,slow⟩ := (unbounded c fp ok).mpr ne B
    obtain ⟨h,⟨a,hits⟩,_⟩ := force _ _ (ok x) slow
    exact ⟨x,h,a,hits⟩

/-- The old quantifier problem is now on the compiled boards. The
right-to-left use of a universal time delay is still conditional. -/
theorem same_obligation {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x))
    (w : Weaves A) (c : cofinal M) :
    (∀ N, ∃ q, value A M q N=0 ∧ ∀ᶠ t in atTop, value A M q t=1) ↔
    (∀ k N, ∃ x h a, coupled A M c k N x (g x) (ok x) h a) := by
  rw [← unbounded_iff w c,late_iff fp ok w c]
  refine ⟨PNP.ArithmeticTransfer.separation_of_transfer,fun ne => CheckedMenu.r1.mpr ?_⟩
  intro f
  by_contra! wins
  exact ne (from_zero fp ok f fun x sat =>
    wins _ ((active (((ok x).2.1 _).mpr List.length_replicate)).mpr ((Plain.zero_live (ok x)).mpr sat)))

end
end BarrierRoundTrip.Timing.Stage
#print axioms BarrierRoundTrip.Timing.Stage.finite
#print axioms BarrierRoundTrip.Timing.Stage.impossible_read
#print axioms BarrierRoundTrip.Timing.Stage.connect
#print axioms BarrierRoundTrip.Timing.Stage.late_iff
#print axioms BarrierRoundTrip.Timing.Stage.same_obligation
