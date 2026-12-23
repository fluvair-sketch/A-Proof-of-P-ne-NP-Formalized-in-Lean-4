import MagicGrid

/-! # Intersecting line supports, not complete witnesses

The board does not have to be decided to specify legal histories. They
are certified by a witness extending the indicated child. One set of
histories is shared by all six line projections.
-/
namespace ForkCover
open PNP LivePairs LiveFork MagicGrid
open PNP.PrefixLanguage (Word)
open Complexity.SAT.ThreeSAT (Witness)
open scoped Classical
noncomputable section

def active (q : Query) := yes q ∧ ¬ Witness q.1 q.2

def history (q : Query) (X : Grid) := ∃ (b : Bool) (w : Word),
  Follow.Ext (child q b) w ∧ tests b X

def permits (q : Query) (c : Context) (t : Triple) :=
  ∃ X, history q X ∧ see X c = t

def common (S : Set Query) (c : Context) (t : Triple) :=
  ∀ q ∈ S, active q → permits q c t

def sectionOf (E : Context → Triple → Prop) := ∃ X : Grid, ∀ c, E c (see X c)

def strong (E : Context → Triple → Prop) :=
  (∀ c i v, ∃ t, E c t ∧ t i = v) ∧ ¬ sectionOf E

def mixed (S : Set Query) := ∀ b, ∃ q ∈ S, Forced q b

def universal (S : Set Query) := ∃ b, ∀ q ∈ S, active q → yes (child q b)

theorem active_of_forced {q b} (h : Forced q b) : active q := ⟨positive h,h.1⟩

theorem some_child {q : Query} (h : active q) : ∃ b, yes (child q b) := by
  by_cases l : yes (child q false)
  · exact ⟨false,l⟩
  · exact ⟨_,((Branches.missing h.1 h.2 l).2 _).mpr rfl⟩

theorem permits_iff (q : Query) (c : Context) (t : Triple) :
    permits q c t ↔ ∃ b, yes (child q b) ∧ (c.1 = b → pm c t) := by
  constructor
  · rintro ⟨X,⟨b,w,cert,pass⟩,eq⟩
    exact ⟨b,⟨w,cert⟩,(project _ _ _).mp ⟨X,pass,eq⟩⟩
  · rintro ⟨b,⟨w,h⟩,par⟩
    obtain ⟨X,ok,e⟩ := (project b c t).mpr par
    exact ⟨X,⟨b,w,h,ok⟩,e⟩

theorem all_pm (S : Set Query) (c : Context) (t : Triple) (h : pm c t) :
    common S c t := by
  intro q _ live
  obtain ⟨b,yesB⟩ := some_child live
  exact (permits_iff _ _ _).mpr ⟨b,yesB,fun _ => h⟩

theorem marginal (S : Set Query) (c : Context) (j : Idx) (v : Bool) :
    ∃ t, common S c t ∧ t j = v := by
  obtain ⟨t,h,e⟩ := full_marginal c j v
  exact ⟨t,all_pm S _ _ h,e⟩

/-- A real forced row or column applies its own constraints. -/
theorem restrict {q : Query} {c : Context} {t : Triple}
    (h : Forced q c.1) (grant : permits q c t) : pm c t := by
  obtain ⟨b,l,g⟩ := (permits_iff _ _ _).mp grant
  exact g ((h.2 b).mp l).symm

theorem exact_pm {S : Set Query} (m : mixed S) (c : Context) (t : Triple) :
    common S c t ↔ pm c t := by
  obtain ⟨q,hq,fo⟩ := m c.1
  exact ⟨fun h => restrict fo (h q hq (active_of_forced fo)), all_pm _ _ _⟩

theorem no_common_iff (S : Set Query) : ¬ universal S ↔ mixed S := by
  constructor
  · intro none b
    by_contra bad
    apply none
    refine ⟨!b,?_⟩
    intro q hq a
    by_contra fail
    have f := Branches.missing a.1 a.2 fail
    rw [Bool.not_not] at f
    exact bad ⟨q,hq,f⟩
  · rintro both ⟨b,win⟩
    obtain ⟨q,hq,f⟩ := both (!b)
    have ne := (f.2 _).mp (win _ hq (active_of_forced f))
    cases b <;> cases ne

/-- Restricting this one local section to its total parity gives the same
legal move on every viable, unfinished query in the cell. -/
theorem decode {S : Set Query} {X : Grid} (h : ∀ c, common S c (see X c))
    {q : Query} (hq : q ∈ S) (a : active q) : yes (child q (move X)) := by
  by_contra fail
  have f := Branches.missing a.1 a.2 fail
  have p : tests (!move X) X := fun i =>
    restrict (c:=(!move X,i)) f (h _ _ hq a)
  have e := reads p
  exact (by decide : ∀ z : Bool, z ≠ !z) _ e

theorem template_section {S : Set Query} {b : Bool} (ok : ∀ q ∈ S, active q → yes (child q b)) :
    ∀ c, common S c (see (template b) c) := by
  intro c q hq live
  obtain ⟨w,hw⟩ := ok q hq live
  exact ⟨template b,⟨b,w,hw,fits _⟩,rfl⟩

theorem section_iff (S : Set Query) : sectionOf (common S) ↔ universal S := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨_,fun _ hq a => decode h hq a⟩
  · rintro ⟨b,h⟩
    exact ⟨_,template_section h⟩

theorem obstruction (S : Set Query) : strong (common S) ↔ mixed S := by
  unfold strong
  rw [section_iff,no_common_iff]
  exact ⟨And.right,fun m => ⟨marginal S,m⟩⟩

/-- Even at a mixed cell, each proper subset of the SIX EQUATIONS has
a common assignment. The lifts realizing different lines may differ. -/
theorem five (S : Set Query) (skip : Context) :
    ∃ X, ∀ c, c ≠ skip → common S c (see X c) :=
  ⟨puncture skip,fun c ne => all_pm _ _ _ ((one_fault skip c).mpr ne)⟩
end
end ForkCover
