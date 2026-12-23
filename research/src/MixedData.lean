import LivePairs

/-! The level-two upper-bound problem on an arbitrary original query. -/
namespace BarrierRoundTrip.Mixed
open LivePairs (Query yes)
open Complexity.SAT.ThreeSAT (Witness)
open Weave.OddCube (Corner origin)
abbrev W := List Bool

def mixed (q : Query) : Prop :=
  yes q ∧ ∃ b : W, b.length = q.1.length + 1 ∧ q.2 <+: b ∧ ¬ Witness q.1 b

def core (q : Query) := q.1.length / 2 + 1

structure Family (q : Query) (v d : ℕ) (a : Corner → W) : Prop where
  distinct : Function.Injective a
  length : ∀ i, (a i).length = d
  extendsRoot : ∀ i, q.2 <+: a i
  verdict : ∀ i, yes (q.1,a i) ↔ i = origin
  positions : ∀ i j k, (a i)[k]? ≠ (a j)[k]? → k%2048 = v%2048
end BarrierRoundTrip.Mixed
