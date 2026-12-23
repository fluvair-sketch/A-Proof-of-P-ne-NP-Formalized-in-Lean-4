import ForkCover

/-! # Outcome-consistent policies are equivalent to ordinary next-bit policies

A context-dependent solver is not assumed to respect an external hidden
variable postulate. We explicitly convert any correct bit to a consistent
square, and conversely. The input is the same public report in both tasks.
-/
namespace PolicyGrid
open MagicGrid ForkCover DescentLaw LivePairs LiveFork PNP FixedTests
open scoped Classical
noncomputable section
variable {Y : Type}

def coherent (F : Y → Context → Triple) :=
  ∀ y i j, F y (false,i) j = F y (true,j) i

def works (S : Set Query) (W : Query → Y) (F : Y → Context → Triple) :=
  ∀ q ∈ S, active q → ∀ c, permits q c (F (W q) c)

/-- Merely producing locally legal answers cannot yield a separation. -/
theorem context_only (S : Set Query) (W : Query → Y) : ∃ F, works S W F := by
  refine ⟨fun _ c => fill 0 false (target c),?_⟩
  exact fun q hq a c => all_pm S _ _ (fill_parity _ _ _) q hq a

def readGrid (F : Y → Context → Triple) (y : Y) : Grid := fun i => F y (false,i)

theorem glued {F : Y → Context → Triple} (h : coherent F) (y : Y) (c : Context) :
    see (readGrid F y) c = F y c := by
  obtain ⟨a,i⟩ := c
  cases a
  · rfl
  · exact funext fun j => h y j i

theorem policy (S : Set Query) (W : Query → Y) :
    (∃ F, coherent F ∧ works S W F) ↔ Solves S W := by
  constructor
  · rintro ⟨F,coh,legal⟩
    refine ⟨fun y => move (readGrid F y),?_⟩
    intro q hq b f
    apply reads
    intro i
    rw [ok,glued coh]
    exact restrict (c:=(b,i)) f (legal q hq (active_of_forced f) _)
  · rintro ⟨d,okd⟩
    refine ⟨fun y => see (template (d y)),fun _ _ _ => rfl,?_⟩
    intro q hq a c
    have live : yes (child q (d (W q))) := by
      by_contra bad
      have e := okd q hq _ (Branches.missing a.1 a.2 bad)
      exact (by decide : ∀ z : Bool, z ≠ !z) _ e
    obtain ⟨w,h⟩ := live
    exact ⟨_,⟨_,w,h,fits _⟩,rfl⟩

/-- If the whole language can be solved by P, one finite level works.
Nothing here bounds P by the fixed six measurement menus. -/
theorem full : ArithmeticTransfer.SourceTransfer ↔
    ¬ ∃ k, ∃ F, coherent F ∧ works Set.univ (view k) F := by
  rw [one_switch]
  constructor
  · rintro ⟨z,hz⟩ ⟨k,F,coh,h⟩
    obtain ⟨x,l,y,r,e⟩ := (OnePoint.same_limit _ _).mp ⟨z,hz⟩ k
    have mix : Clash Set.univ (view k) := ⟨_,Set.mem_univ _,_,Set.mem_univ _,l,r,e⟩
    exact (clash_iff _ _).mp mix ((policy _ _).mp ⟨F,coh,h⟩)
  · intro no
    apply (OnePoint.same_limit _ _).mpr
    intro k
    have mix : Clash Set.univ (view k) := (clash_iff _ _).mpr
      (fun d => no ⟨k,(policy _ _).mpr d⟩)
    obtain ⟨x,_,y,_,l,r,e⟩ := mix
    exact ⟨x,l,y,r,e⟩
end
end PolicyGrid
