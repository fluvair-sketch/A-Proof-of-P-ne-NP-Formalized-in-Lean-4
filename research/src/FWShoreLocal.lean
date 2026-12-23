import FWShoreSix

/-! Preservation of every safe abstract state reduces to supports of
    at most six initial choices. The closure of a support can be much
    larger than the support. No assumption about the cost of computing
    that closure, or about six steps of execution, is made. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open scoped Classical
noncomputable section
variable {P : Packet} {e : Features} {U V : Set Bits} {D : Finset Bits}

def baseSafe (P : Packet) (U : Set Bits) := FullStable P U ∧ Disjoint U (banned P)
def growFrom (P : Packet) (D : Finset Bits) : Set Bits :=
  {z | ∀ U, FullStable P U → (↑D : Set Bits) ⊆ U → z∈U}

theorem initial (P : Packet) (D : Finset Bits) : (↑D : Set Bits) ⊆ growFrom P D :=
  fun _ h _ _ m => m h

theorem inside (ok : FullStable P U) (sub : (↑D : Set Bits) ⊆ U) :
    growFrom P D ⊆ U := fun _ h => h _ ok sub

theorem closedFrom (P : Packet) (D : Finset Bits) : FullStable P (growFrom P D) :=
  fun _ m _ s r => s (mono P (inside s r) m)

theorem enlarge (P : Packet) (e : Features) (sub : U ⊆ V) :
    expand P e U ⊆ expand P e V := by
  rintro x ⟨y,h,l,t⟩
  exact ⟨y,sub h,l,t⟩

def small (P : Packet) (D : Finset Bits) :=
  D.card≤6 ∧ ∀ x ∈ D, x.length=width P.w

/-- Test the immediate new consequences only. A different witness
    may be used for each head. Long derivations in growFrom are allowed. -/
def localTest (P : Packet) (e : Features) (D : Finset Bits) :=
  Disjoint (growFrom P D) (banned P) →
    Disjoint (expand P e ↑D) (banned P) ∧
    FullStep P (expand P e ↑D) ⊆ expand P e (growFrom P D)

def works (P : Packet) (e : Features) :=
  ∀ D : Finset Bits, small P D → localTest P e D

theorem six_criterion (P : Packet) (e : Features) :
    works P e ↔ ∀ U, baseSafe P U → baseSafe P (expand P e U) := by
  constructor
  · intro law A hA
    constructor
    · intro z hz
      obtain ⟨B,size,rows,step⟩ := six P e A hz
      have sub : (B : Set Bits) ⊆ A := fun x hx => (rows x hx).1
      have ch := inside hA.1 sub
      have localOK := law B ⟨size,fun x hx => (rows x hx).2⟩ (hA.2.mono_left ch)
      exact enlarge P e ch (localOK.2 step)
    apply Set.disjoint_left.mpr
    intro z m bad
    obtain ⟨x,h,l,eq⟩ := m
    have sub : (↑({x} : Finset Bits) : Set Bits) ⊆ A := by simpa using h
    have size : small P {x} := by simp [small,l]
    have check := law {x} size (hA.2.mono_left (inside hA.1 sub))
    exact Set.disjoint_left.mp check.1
      (show z∈expand P e (↑({x} : Finset Bits) : Set Bits) from ⟨x,by simp,l,eq⟩) bad
  intro all D _ good
  have inc := enlarge P e (initial P D)
  have y := all (growFrom P D) ⟨closedFrom P D,good⟩
  exact ⟨y.2.mono_left inc,fun _ t => y.1 (mono P inc t)⟩

theorem small_obstruction (h : baseSafe P U) (fail : ¬baseSafe P (expand P e U)) :
    ∃ D : Finset Bits, small P D ∧ (↑D : Set Bits) ⊆ U ∧
      Disjoint (growFrom P D) (banned P) ∧ ¬localTest P e D := by
  by_cases a : Disjoint (expand P e U) (banned P)
  · have bad : ¬FullStable P (expand P e U) := fun u => fail ⟨u,a⟩
    obtain ⟨z,hit,out⟩ := Set.not_subset.mp bad
    obtain ⟨B,size,rows,step⟩ := six P e U hit
    have inc : (B : Set Bits) ⊆ U := fun x hx => (rows x hx).1
    have sub := inside h.1 inc
    have clean := h.2.mono_left sub
    exact ⟨B,⟨size,fun x hx => (rows x hx).2⟩,inc,clean,
      fun good => out (enlarge P e sub ((good clean).2 step))⟩
  obtain ⟨z,hit,bad⟩ := Set.not_disjoint_iff.mp a
  obtain ⟨x,inU,l,eq⟩ := hit
  have sub : (↑({x} : Finset Bits) : Set Bits) ⊆ U := by simpa using inU
  have clean := h.2.mono_left (inside h.1 sub)
  refine ⟨{x},by simp [small,l],sub,clean,fun good => ?_⟩
  exact Set.disjoint_left.mp (good clean).1
    (show z∈expand P e (↑({x} : Finset Bits) : Set Bits) from ⟨x,by simp,l,eq⟩) bad

variable {k : ℕ} {A : TM k} {l : ℕ}

theorem pay_once (A : TM k) (l : ℕ) (e : Features)
    (start : ∃ U, baseSafe (Select.packet A l) U)
    (leg : legal (Select.packet A l) e)
    (budget : ceiling (Select.packet A l) e ≤ (Shore.page A l).length^3)
    (proof : works (Select.packet A l) e) : Shore.page A l∈Shore.Q := by
  obtain ⟨V,h⟩ := start
  obtain ⟨closedV,goodV⟩ := (six_criterion _ _).mp proof V h
  exact settle A l e _ leg ⟨closedV,common _ _ _,goodV⟩ ((bill_le ..).trans budget)

theorem obstruction (own : Shore.real A l)
    (leg : legal (Select.packet A l) e)
    (fee : priceFor (Select.packet A l) e ≤ (Shore.page A l).length^3) :
    let p := Select.packet A l
    ∃ D : Finset Bits, small p D ∧ (↑D : Set Bits) ⊆ traceSet p ∧
      Disjoint (growFrom p D) (banned p) ∧ ¬localTest p e D := by
  intro p
  have h : baseSafe p (traceSet p) := start_negative p (Shore.negative own)
  apply small_obstruction h
  rintro ⟨g,a⟩
  exact Shore.no own (settle A l e _ leg ⟨g,common _ _ _,a⟩ fee)

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.six_criterion
#print axioms FinalWeave.ShoreGuard.small_obstruction
#print axioms FinalWeave.ShoreGuard.pay_once
#print axioms FinalWeave.ShoreGuard.obstruction
