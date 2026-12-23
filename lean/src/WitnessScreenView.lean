import WitnessScreenFP

/-! The two public boards have exactly the same native level-two row
observations at every legal address. Even the collection of trial results
used by the polynomial control adds no distinction. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section
variable {a : Bits}

theorem similar (φ : CNF) (len : a.length=2) (i j : Circuit.I) :
    obs 2 (packed (Static.base (board false φ))) (Static.main a i) =
    obs 2 (packed (Static.base (board true φ))) (Static.main a j) := by
  have left := Static.radius Static.first (source false φ) 2 a len i
  have right := Static.radius Static.first (source true φ) 2 a len j
  have e : Static.exponent (source false φ) 2=Static.exponent (source true φ) 2 := by
    have h (b : Bool) : Pinned.exact3 (source b φ) = front b ++ rest φ := by
      rw [Pinned.exact3,strip,counter];rfl
    rw [Static.exponent,Static.exponent,h,h,CNF.encode_append,CNF.encode_append,
      List.length_append,List.length_append,length_front true]
  rw [←e] at right
  unfold board
  rw [Static.base_pack,Static.base_pack]
  unfold obs wire
  refine PowerCone.paired_of_first _ _ _ _ ?_ (Nat.add_right_cancel (left.trans right.symm)) _ left
  have first (g : CNF) (z : Bits) :
      (pair (pair (CNF.encode (Lift.unitClause 0 :: g)) []) z)[0]?=some true := by
    simp only [CNF.encode_cons,Lift.unitClause,Clause.encode_cons',List.cons_append,pair_cons_eq]
    rfl
  simp only [packed,Static.root,fixed,front,Pinned.units,List.cons_append,List.nil_append,first]

def reports (x y : Bits) :=
  x.length=y.length ∧
  (∀ a, Static.valid x a ↔ Static.valid y a) ∧
  (∀ a, Static.valid x a → ∀ i j, obs 2 (packed (Static.base x)) (Static.main a i)=
      obs 2 (packed (Static.base y)) (Static.main a j)) ∧
  (∀ k i j l : ℕ, i<k → j<k → l<2*k → (Wall.succeeds x k i j l ↔ Wall.succeeds y k i j l))

theorem misses (b : Bool) (φ : CNF) {k i j l : ℕ} (a : i<k) (d : j<k) (e : l<2*k) :
    ¬Wall.succeeds (board b φ) k i j l := by
  intro p
  have h := restricted b φ _ p
  exact (profile a d e).elim (fun q => Bool.false_ne_true (h.1.symm.trans q))
    (fun q => Bool.false_ne_true (h.2.symm.trans q))

theorem twins (φ : CNF) : reports (board false φ) (board true φ) := by
  have valid (b : Bool) (a : Bits) : Static.valid (board b φ) a ↔ a.length=2 :=
    ⟨fun p => ((shape b φ).2 a).mp p.1,fun l => (table b φ l).1⟩
  exact ⟨same_size _,fun a => (valid false a).trans (valid true a).symm,
    fun _ p => similar _ ((valid _ _).mp p),
    fun _ _ _ _ a b c => iff_of_false (misses _ _ a b c) (misses _ _ a b c)⟩

def limited (L : Language) := ∀ x y, reports x y → (x∈L ↔ y∈L)

theorem must_fail {L : Language} (limitedTo : limited L) {φ : CNF} (h : φ.Satisfiable) :
    Outside.mistake L (board false φ) ∨ Outside.mistake L (board true φ) := by
  by_contra! ok
  have f := not_not.mp (show ¬Outside.mistake L (board false φ) from ok.1)
  have t := not_not.mp (show ¬Outside.mistake L (board true φ) from ok.2)
  have e := f.symm.trans ((limitedTo _ _ (twins φ)).trans t)
  simp [language,h] at e

end
end Elevator.Screen
#print axioms Elevator.Screen.twins
#print axioms Elevator.Screen.must_fail
