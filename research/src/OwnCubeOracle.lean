import OwnCubePublic
import OwnSource

/-! The free side language can be the original Q itself, with
the very public presentation just constructed. The hidden slice
remains a different source of information. Equivalence of an export
principle to separation is recorded as a check on logical strength. -/
namespace CoastlineQ.Own.Cube.Public
open Complexity
open Weave.OddCube
open KnotRoundTrip.Next
open BarrierRoundTrip
open ThreeBarriers
open PNP.ArithmeticTransfer
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section

theorem lang_eq (k : Corner) {q : Polynomial ℕ}
    (h : Coast.Contract Shore.dom Shore.body Shore.width q) :
    UniformStack.lang K15Code.f (Polynomial.X^3) q (rules k)=Shore.Q := by
  ext p
  exact (Stack.explicit_iff _ _ _ _ _).symm.trans (explicit k h p).symm

theorem side_Q (U : BooleanOracle) :
    ∃ (B : BooleanOracle) (L : Language),
      (∀ x, B (false::x)=U x) ∧ AccessGap.represents B L ∧ BarrierRoundTrip.Relative.both B L ∧
      ¬BarrierRoundTrip.Relative.fast (ExtraOracle.plus B Shore.Q) L ∧
      ∀ H∈PH, ¬BarrierRoundTrip.Relative.fast (ExtraOracle.plus B H) L := by
  obtain ⟨B,L,common,table,both,_,hard,all⟩ := ExtraOracle.side_and_stack U
  obtain ⟨q,h⟩ := Shore.contract
  have bad := all (Polynomial.X^3) q (rules origin) (public_rules origin)
  rw [lang_eq origin h] at bad
  exact ⟨B,L,common,table,both,bad,hard⟩

theorem public_and_hidden (U : BooleanOracle) (s : Supply) :
    ThreeBarriers.PublicForm Shore.Q ∧ Shore.Q∈Complexity.P ∧
    (∃ (B : BooleanOracle) (L : Language), (∀ x, B (false::x)=U x) ∧
      AccessGap.represents B L ∧ BarrierRoundTrip.Relative.both B L ∧
      ¬BarrierRoundTrip.Relative.fast (ExtraOracle.plus B Shore.Q) L) := by
  obtain ⟨B,L,h,a,b,out,_⟩ := side_Q U
  exact ⟨level.1,(public_round_trip (Source.supply ⟨s⟩) Shore.Q).mp level.1,B,L,h,a,b,out⟩

theorem export_strength (U : BooleanOracle) :
    (Nonempty Supply → OracleExport U) ↔ SourceTransfer := by
  constructor
  · intro give
    have h : Complexity.P≠Complexity.NP :=
      (proposed_exit U).mp fun eq => give (supply_of_collapse eq)
    exact fun s => (h (Source.supply s)).elim
  intro h
  have lift := (proposed_exit U).mpr (separation_of_transfer h)
  exact fun s => lift (Source.supply s)

end
end CoastlineQ.Own.Cube.Public
#print axioms CoastlineQ.Own.Cube.Public.side_Q
#print axioms CoastlineQ.Own.Cube.Public.public_and_hidden
#print axioms CoastlineQ.Own.Cube.Public.export_strength
