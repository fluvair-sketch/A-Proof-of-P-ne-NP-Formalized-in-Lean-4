import NativeSelector
import FiberEnergy
import LossBound

/-! # Original level-k signatures, crossed views and the first decisive probe

A board consists only of original queries. The double view is used to choose
the proof's test; it is not given to the solver. No invariance between two
different compiled boards is postulated.
-/
namespace JoinedMenu
open GateSelf WalshCube TraceSum FiberEnergy PNP LivePairs LastSplit PivotFiber
open PNP.TriangleSimulation (Probe inventory)
open scoped Classical
noncomputable section
variable {r k : ℕ} {s : List Probe} {t : Probe}

abbrev Board (r : ℕ) := Vec r → Bool → Query

def observe {Y : Type} (f : Query → Y) (q : Board r) (v : Vec r) :=
  (f (q v false), f (q v true))

def before (k : ℕ) (s : List Probe) (q : Query) :=
  (view (k-1) q,s.map fun j => j.answer (code q))

def single (t : Probe) (q : Query) := t.answer (code q)

def after (k : ℕ) (s : List Probe) (t : Probe) (q : Query) :=
  (before k s q,single t q)

def Suffices {Y : Type} (f : Query → Y) := ∀ x y, f x = f y → (yes x ↔ yes y)

def Fits (q : Board r) (u : Vec r) := ∀ v tag, yes (q v tag) ↔ dot u v ≠ 0

theorem after_suffices (h : Last k s t) : Suffices (after k s t) := by
  have guard (x y : Query) (e : after k s t x = after k s t y) (a : yes x) : yes y := by
    by_contra b
    have pre := Prod.mk.inj e
    have old := Prod.mk.inj pre.1
    refine h.separates (x,y) ⟨⟨a,b⟩,old.1,?_⟩ pre.2
    have edges : (s.map fun j => j.answer (code x)) = s.map fun j => j.answer (code y) := old.2
    exact List.map_inj_left.mp edges
  exact fun x y e => ⟨guard x y e,guard y x e.symm⟩

theorem full_suffices (h : SolvableAt k) : Suffices (view k) := by
  rintro x y e
  obtain ⟨d,rfl,ok⟩ := h
  have a : d.answers x.1 x.2 = d.answers y.1 y.2 := congrArg d.decode e
  exact (ok _ _).symm.trans ((iff_of_eq (congrArg (fun b => b = true) a)).trans (ok _ _))

theorem invisible_before (h : Last k s t) : ¬ Suffices (before k s) := by
  obtain ⟨p,⟨a,b⟩,prev,eq⟩ := h.witness
  intro suff
  exact b ((suff _ _ (Prod.ext prev (List.map_congr_left eq))).mp a)

theorem room {Y : Type} (f : Query → Y) (q : Board r)
    (few : (classes (observe f q)).card < Fintype.card (Vec r)) :
    ∃ u, u ≠ 0 ∧ energy (observe f q) u < 1 := small _ few

/-- Whatever character is actually realized on this board is protected
at unit energy. A low-energy character and a live character need not coincide. -/
theorem protected_energy {Y : Type} {f : Query → Y} (ok : Suffices f)
    {q : Board r} {u : Vec r} (real : Fits q u) : energy (observe f q) u = 1 := by
  apply (unit_iff _ _).mpr
  intro v w e
  have a := (real v false).symm.trans ((ok _ _ (congrArg Prod.fst e)).trans (real w false))
  have b : dot u v = 0 ↔ dot u w = 0 := not_iff_not.mp a
  simp only [chi, b]

/-- This assumes the preceding observations and the actual extra probe,
not the full inventory with all other new probes reinstated. -/
theorem protected_last (h : Last k s t) {q : Board r} {u : Vec r} (live : Fits q u) :
    energy (observe (after k s t) q) u = 1 := protected_energy (after_suffices h) live

theorem clash {Y : Type} {f : Query → Y} {q : Board r} {u : Vec r}
    (live : Fits q u) (low : energy (observe f q) u < 1) :
    ∃ v w, observe f q v = observe f q w ∧ ∀ b, opp (q v b,q w b) := by
  obtain ⟨v,w,e,ne⟩ := (less_iff _ _).mp low
  by_cases a : dot u v = 0
  · have b : dot u w ≠ 0 := by intro c; simp [chi,a,c] at ne
    exact ⟨w,v,e.symm,fun z => ⟨(live w z).mpr b,fun h => (live v z).mp h a⟩⟩
  · have b : dot u w = 0 := by by_contra c; simp [chi,a,c] at ne
    exact ⟨v,w,e,fun z => ⟨(live v z).mpr a,fun h => (live w z).mp h b⟩⟩

theorem full_advance (a : Seed.State) {q : Board r} {u : Vec r}
    (live : Fits q u) (low : energy (observe (view (Seed.splitAt a)) q) u < 1) :
    ∃ b : Seed.State, Seed.Beats a b := by
  obtain ⟨v,w,e,op⟩ := clash live low
  exact ⟨⟨(q v false,q w false),op false⟩,congrArg Prod.fst e⟩

/-- The two errors are from the SAME table on the two tag groups. Each
point contributes one false-tag and one true-tag call, possibly swapped. -/
theorem errors {Y : Type} (f : Query → Y) (q : Board r) (u : Vec r) (d : Y → Bool)
    (eps : ℚ) (pos : 0 ≤ eps) (low : energy (observe f q) u ≤ eps^2) :
    1-eps ≤ LossBound.loss (observe f q) u (d ∘ Prod.fst) +
      LossBound.loss (observe f q) u (d ∘ Prod.snd) :=
  LossBound.two _ _ _ _ _ pos low

theorem realized (u : Vec r) : ∃ q : Board r, Fits q u := by
  obtain ⟨x,hx⟩ := NativeSelector.compile ({u} : Finset (Vec r))
  refine ⟨fun v b => (x,NativeSelector.addr v b),fun v b => ?_⟩
  exact (hx v b).trans (by simp [listens])
end
end JoinedMenu
