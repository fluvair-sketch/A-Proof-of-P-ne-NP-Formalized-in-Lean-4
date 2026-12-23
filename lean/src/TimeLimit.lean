import FullExterior

/-! # The exact two-order identity on all public observations

M need not be nested. Cofinality is eventual domination of every fixed
finite checked batch. The two time limits are genuine eventual values.
The spatial operation on arbitrary predicates is ultrafilter extension.
-/
namespace TimeLimit
open FullExterior LivePairs NoRepair CheckedMenu OneStream Filter
open scoped Classical
noncomputable section

def hit (M : Menus) (t : ℕ) := {q | ¬miss (M t) q}
def outside (u : Lift) := ∃ a, win a ∈ u
def defect (u : Lift) := positive u ∧ ¬outside u

theorem hit_iff (M : Menus) (t : ℕ) (q : Query) :
    q ∈ hit M t ↔ ∃ f ∈ M t, good f q := by simp [hit,miss]

theorem member (M : Menus) (t : ℕ) (u : Lift) :
    hit M t ∈ u ↔ ∃ f ∈ M t, win f ∈ u := by
  constructor
  · intro h
    have e : ∀ᶠ q in u, ∃ f ∈ M t, good f q :=
      (show ∀ᶠ q in u, q ∈ hit M t from h).mono fun q goodAt => (hit_iff _ _ _).mp goodAt
    exact (Ultrafilter.eventually_exists_mem_iff (f:=u) (P:=fun f q => good f q)
      (M t).finite_toSet).mp e
  · rintro ⟨a,ha,x⟩
    exact (show ∀ᶠ q in u, good a q from x).mono fun q ok => (hit_iff M t q).mpr ⟨a,ha,ok⟩

theorem same_clock {u v : Lift} (eq : same u v) (M : Menus) (t : ℕ) :
    hit M t ∈ u ↔ hit M t ∈ v := by
  rw [member,member];simp_rw [receipt eq]

theorem same_tail {u v : Lift} (eq : same u v) : outside u ↔ outside v := by
  unfold outside;simp_rw [receipt eq]

theorem loss_all {u : Lift} (h : defect u) (M : Menus) (t : ℕ) : hit M t ∉ u := by
  intro e;obtain ⟨a,_,m⟩ := (member _ _ _).mp e;exact h.2 ⟨a,m⟩

variable {M : Menus}

theorem real (c : cofinal M) (q : Query) : ∀ᶠ t in atTop, (q ∈ hit M t ↔ yes q) := by
  by_cases ok : yes q
  · obtain ⟨f,goodQ⟩ := hardwire q ok
    obtain ⟨t,enough⟩ := c {f}
    refine (eventually_ge_atTop t).mono fun i ge => ⟨fun _ => ok,fun _ => ?_⟩
    exact fun none => enough i ge _ none _ (Finset.mem_singleton_self _) goodQ
  · refine Eventually.of_forall fun t => ⟨fun e => ?_,fun y => (ok y).elim⟩
    obtain ⟨f,_,solved⟩ := (hit_iff _ _ _).mp e
    exact sound f q solved

theorem ideal (c : cofinal M) (u : Lift) : ∀ᶠ t in atTop, (hit M t ∈ u ↔ outside u) := by
  by_cases yesU : outside u
  · obtain ⟨f,atU⟩ := yesU
    obtain ⟨n,enough⟩ := c {f}
    refine (eventually_ge_atTop n).mono fun t le => ⟨fun _ => ⟨f,atU⟩,fun _ => ?_⟩
    exact (show ∀ᶠ q in u, good f q from atU).mono fun q e none =>
      enough _ le q none f (Finset.mem_singleton_self _) e
  · refine Eventually.of_forall fun t => ⟨fun e => ?_,fun v => (yesU v).elim⟩
    obtain ⟨f,_,mem⟩ := (member _ _ _).mp e;exact ⟨f,mem⟩

def timeFirst (M : Menus) (u : Lift) := {q | ∀ᶠ t in atTop, q ∈ hit M t} ∈ u
def spaceFirst (M : Menus) (u : Lift) := ∀ᶠ t in atTop, hit M t ∈ u

theorem first (c : cofinal M) (u : Lift) : timeFirst M u ↔ positive u := by
  have eq : {q | ∀ᶠ t in atTop, q ∈ hit M t} = OnePoint.pos := by
    ext q;constructor
    · intro yesT;obtain ⟨_,e,p⟩ := (yesT.and (real c q)).exists;exact p.mp e
    · intro h;exact (real c q).mono fun _ ok => ok.mpr h
  unfold timeFirst;rw [eq];rfl

theorem second (c : cofinal M) (u : Lift) : spaceFirst M u ↔ outside u := by
  constructor
  · intro always
    obtain ⟨_,e,p⟩ := (always.and (ideal c u)).exists;exact p.mp e
  · intro h;exact (ideal c u).mono fun _ ok => ok.mpr h

theorem commutator (c : cofinal M) (u : Lift) :
    timeFirst M u ∧ ¬spaceFirst M u ↔ defect u := by rw [first c,second c];rfl

theorem never_reverse (c : cofinal M) (u : Lift) : spaceFirst M u → timeFirst M u := by
  rw [first c,second c]
  rintro ⟨f,atU⟩
  exact (show ∀ᶠ q in u, good f q from atU).mono fun q h => sound f q h

theorem of_opposed {u v : Lift} (a : opposed u v) : defect u :=
  ⟨a.2.1,fun ⟨f,h⟩ => lost a f h⟩

/-- A fiber with opposite *actual* truth values guarantees a persistent
failure of every finite menu, never by a fixed-level assumption. -/
theorem every_stage {u v : Lift} (a : opposed u v) (M : Menus) (t : ℕ) :
    ∀ᶠ q in u, yes q ∧ miss (M t) q := by
  have no : (hit M t)ᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr (loss_all (of_opposed a) M t)
  exact (show ∀ᶠ q in u, yes q from a.2.1).and
    ((show ∀ᶠ q in u, q ∉ hit M t from no).mono fun _ h => not_not.mp h)
end
end TimeLimit
