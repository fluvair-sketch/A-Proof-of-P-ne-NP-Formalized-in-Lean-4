import FWShoreLocal

/-! Fix the old trace. A bad quotient is witnessed by one small support
    with a forbidden alias or with an uncovered successor. The check
    uses membership in the full old label image; different successors
    need not be backed by the same old word. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next Coast.Native
open CoastlineQ CoastlineQ.Own Quant
open scoped Classical
noncomputable section

def atMostSix (P : Packet) (e : Features) (U : Set Bits) :=
  ∀ D : Finset Bits, small P D → (↑D : Set Bits) ⊆ U →
    Disjoint (expand P e ↑D) (banned P) ∧
    FullStep P (expand P e ↑D) ⊆ expand P e U

theorem check_iff (P : Packet) (e : Features) (U : Set Bits) :
    atMostSix P e U ↔ baseSafe P (expand P e U) := by
  constructor
  · intro law
    constructor
    · intro z hz
      obtain ⟨B,num,rows,step⟩ := six P e U hz
      exact (law B ⟨num,fun x hx => (rows x hx).2⟩ (fun x hx => (rows x hx).1)).2 step
    apply Set.disjoint_left.mpr
    intro z m bad
    obtain ⟨x,h,l,eq⟩ := m
    have sub : (↑({x} : Finset Bits) : Set Bits) ⊆ U := by simpa using h
    have size : small P {x} := by simp [small,l]
    exact Set.disjoint_left.mp (law {x} size sub).1
      (show z∈expand P e (↑({x} : Finset Bits) : Set Bits) from ⟨x,by simp,l,eq⟩) bad
  intro whole D _ sub
  have inc := enlarge P e sub
  exact ⟨whole.2.mono_left inc,fun _ t => whole.1 (mono P inc t)⟩

def obstructionAt (P : Packet) (e : Features) (U : Set Bits) :=
  ∃ D : Finset Bits, small P D ∧ (↑D : Set Bits) ⊆ U ∧
    ((∃ z, z∈expand P e ↑D ∧ z∈banned P) ∨
      ∃ z, z∈FullStep P (expand P e ↑D) ∧ z∉expand P e U)

theorem obstruction_iff (P : Packet) (e : Features) (U : Set Bits) :
    obstructionAt P e U ↔ ¬atMostSix P e U := by
  constructor
  · rintro ⟨D,size,sub,h⟩ law
    rcases h with ⟨z,x,f⟩|⟨z,x,f⟩
    · exact Set.disjoint_left.mp (law D size sub).1 x f
    exact f ((law D size sub).2 x)
  intro no
  by_contra fail
  apply no
  intro D size sub
  constructor
  · apply Set.disjoint_left.mpr
    exact fun z hit bad => fail ⟨D,size,sub,.inl ⟨z,hit,bad⟩⟩
  intro z hit
  exact Classical.byContradiction
    (fun absent => fail ⟨D,size,sub,.inr ⟨z,hit,absent⟩⟩)

variable {j : ℕ} {A : TM j} {l : ℕ} {e : Features}

/-- A prompt for building a code. The budget is for this explicit
    positive/negative dictionary implementation only. -/
def affordable (A : TM j) (l : ℕ) (e : Features) :=
  legal (Select.packet A l) e ∧
  priceFor (Select.packet A l) e ≤ (Shore.page A l).length^3

def checked (A : TM j) (l : ℕ) (e : Features) :=
  let P := Select.packet A l
  atMostSix P e (traceSet P)

theorem small_code (cheap : affordable A l e) (pass : checked A l e) :
    Shore.page A l∈Shore.Q := by
  have accepted := (check_iff _ _ _).mp pass
  exact settle A l e _ cheap.1 ⟨accepted.1,common _ _ _,accepted.2⟩ cheap.2

theorem every_cheap_fails (no : Shore.page A l∉Shore.Q) (cheap : affordable A l e) :
    let P := Select.packet A l
    obstructionAt P e (traceSet P) := by
  intro P
  exact (obstruction_iff _ _ _).mpr (fun ok => no (small_code cheap ok))

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.check_iff
#print axioms FinalWeave.ShoreGuard.obstruction_iff
#print axioms FinalWeave.ShoreGuard.small_code
#print axioms FinalWeave.ShoreGuard.every_cheap_fails
