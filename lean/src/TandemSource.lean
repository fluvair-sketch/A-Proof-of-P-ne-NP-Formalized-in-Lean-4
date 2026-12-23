import TandemClause

/-! Decode all actual clauses of the visible SAT problem. The
source is the current P column and the standard ThreeSAT reduction. -/
namespace KnotRoundTrip.Next.Shore.Tandem
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open Pick (Block stream)
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}

def message (z : Bits) := ThreeSAT.reduction (Elevator.Middle.col false z)
def formula (z : Bits) := stream (message z)
def span (z : Bits) := (message z).length
def test (z : Bits) := Elevator.Middle.col false z∈SAT.language

theorem listed (r : Block) (l : Lit) :
    l∈r.clause ↔ ∃ i, letter r i=l := by
  simp only [Block.clause,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem letters (f : ℕ → Block) (n : ℕ) (x : Bits) :
    Pick.satisfies f n x ↔ common f n (Assignment.get x) := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [Clause.eval,List.any_eq_true]
  constructor
  · rintro ⟨l,v,k⟩
    obtain ⟨i,rfl⟩ := (listed _ _).mp v
    exact ⟨i,beq_iff_eq.mp k⟩
  rintro ⟨i,g⟩
  exact ⟨_,(listed _ _).mpr ⟨i,rfl⟩,beq_iff_eq.mpr g⟩

theorem finite (x : Bits) :
    (∃ a, common (stream x) x.length a) ↔ ∃ y, Pick.satisfies (stream x) x.length y := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨Assignment.ofFn (x.length+1) u,(letters _ _ _).mpr ?_⟩
    intro j g
    obtain ⟨i,q⟩ := h j g
    have k := Pick.ranges x _ j g _ ((listed _ _).mpr ⟨i,rfl⟩)
    exact ⟨i,(Assignment.ofFn_get _ (Nat.lt_succ_of_le k)).trans q⟩
  rintro ⟨y,h⟩
  exact ⟨_,(letters _ _ _).mp h⟩

theorem exact (z : Bits) : (∃ u, common (formula z) (span z) u) ↔ test z := by
  rw [formula,span,finite,test,ThreeSAT.mem_language_iff_reduction_mem]
  obtain ⟨φ,e,h⟩ := BarrierRoundTrip.Lift.canonical (Elevator.Middle.col false z)
  rw [message,e,ThreeSAT.encode_mem_language_iff,and_iff_right h]
  exact exists_congr fun _ => Pick.read_all h (Pick.sufficient _) _

theorem original (x : Bits) : test (Overall.compress (Overall.source x)) ↔ x∈SAT.language := by
  rw [test,Overall.hit,Overall.fixed,(Overall.actual _ _).1]

end
end KnotRoundTrip.Next.Shore.Tandem
