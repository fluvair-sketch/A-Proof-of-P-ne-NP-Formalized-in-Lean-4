import ContextSquare

/-! Why missed positives are harmless for the EXISTENCE of a board.
An arbitrary accepted panel need not itself be a true square. -/
namespace BarrierRoundTrip.Context
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

theorem length_cap {k : ℕ} {q : Query} {A : Grid} (sq : Square k q A)
    (i j : I) : (A i j).length ≤ q.1.length+1 := by
  obtain ⟨n,cap,le⟩ := (sq.1 i).1
  exact (le j).2.trans_le cap

theorem base_pre {k : ℕ} {q : Query} {A : Grid} (sq : Square k q A)
    (i j : I) : q.2 <+: A i j := by
  obtain ⟨_,_,le⟩ := (sq.1 i).1
  exact (le j).1

/-- Every row has distinct equal-length entries. If they all extend p,
each must have strictly greater length than p. -/
theorem deeper {k : ℕ} {q : Query} {A : Grid} (sq : Square k q A)
    {p : W} (under : underPrefix p A) (i j : I) : p.length < (A i j).length := by
  obtain ⟨n,_,le⟩ := (sq.1 i).1
  by_contra! shallow
  have top : n ≤ p.length := (le j).2.symm.trans_le shallow
  have fixed (b : I) : A i b = p := by
    have bound := (le b).2.trans_le top
    obtain ⟨u,e⟩ := under i b
    rw [← e,List.length_append] at bound
    have zero : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [← e,zero,List.append_nil]
  exact (by decide : (none : I) ≠ some 0)
    (sq.2.2.1 i ((fixed none).trans (fixed (some 0)).symm))

def below (k : ℕ) (q : Query) (p : W) :=
  ∃ A : Grid, Square k q A ∧ underPrefix p A

/-- Select by length of a shared prefix, not by a common depth of the
rows. The original public context q is the same throughout. -/
theorem terminal {k : ℕ} {q : Query} {p : W} (hit : below k q p) :
    ∃ A : Grid, Square k q A ∧ underPrefix p A ∧ ∀ i j, ¬below k q (A i j) := by
  let P : ℕ → Prop := fun n => ∃ b : W, p <+: b ∧ b.length = n ∧ below k q b
  have cap : p.length ≤ q.1.length+1 := by
    obtain ⟨A,sq,h⟩ := hit
    exact (h none none).length_le.trans (length_cap sq _ _)
  have ok : P p.length := ⟨p,List.prefix_rfl,rfl,hit⟩
  obtain ⟨b,post,len,A,sq,h⟩ := Nat.findGreatest_spec cap ok
  refine ⟨A,sq,fun i j => post.trans (h i j),fun i j next => ?_⟩
  have most := Nat.le_findGreatest (P:=P) (length_cap sq i j)
    ⟨A i j,post.trans (h i j),rfl,next⟩
  exact (Nat.not_lt_of_ge (most.trans_eq len.symm)) (deeper sq h i j)

def checkGrid (l : ℕ) (q : Query) (A : Grid) :=
  ∀ i j, found l (packed q) (cell q A i j) ↔ j=i

theorem correct_last {k l : ℕ} (back : recovers k l)
    {q : Query} {A : Grid} (sq : Square k q A)
    (last : ∀ i j, ¬below k q (A i j)) : checkGrid l q A := by
  intro i j
  constructor
  · exact fun ok => ((sq.1 i).2 j).mp (sound ok)
  · intro eq
    have live := ((sq.1 i).2 j).mpr eq
    by_contra miss
    exact last i j (back q (A i j) (base_pre sq i j) live miss)

/-- If a hidden live off-diagonal entry invalidates a claimed board,
its very own missed prefix supplies a real square below it. -/
theorem repair {k l : ℕ} (back : recovers k l)
    {q : Query} {A : Grid} (geom : Board.geometry k q A)
    (test : checkGrid l q A) :
    Square k q A ∨ ∃ i j, j ≠ i ∧ yes (cell q A i j) ∧ below k q (A i j) := by
  by_cases bad : ∃ i j, j ≠ i ∧ yes (cell q A i j)
  · obtain ⟨i,j,ne,live⟩ := bad
    obtain ⟨_,_,le⟩ := geom.1 i
    exact Or.inr ⟨i,j,ne,live,back q (A i j) (le j).1 live (mt (test i j).mp ne)⟩
  · refine Or.inl ⟨fun i => ⟨geom.1 i,fun j => ⟨?_,?_⟩⟩,geom.2⟩
    · exact fun h => Classical.byContradiction fun ne => bad ⟨i,j,ne,h⟩
    · exact fun eq => sound ((test i j).mpr eq)

theorem exchange {k l : ℕ} (back : recovers k l) (q : Query) (p : W) :
    below k q p ↔
    ∃ A : Grid, underPrefix p A ∧ Board.geometry k q A ∧ checkGrid l q A := by
  constructor
  · intro hit
    obtain ⟨A,sq,h,last⟩ := terminal hit
    exact ⟨A,h,⟨fun i => (sq.1 i).1,sq.2⟩,correct_last back sq last⟩
  · rintro ⟨A,h,geom,test⟩
    rcases repair back geom test with sq|⟨i,j,_,_,B,sq,lower⟩
    · exact ⟨A,sq,h⟩
    · exact ⟨B,sq,fun u v => (h i j).trans (lower u v)⟩

end
end BarrierRoundTrip.Context

#print axioms BarrierRoundTrip.Context.terminal
#print axioms BarrierRoundTrip.Context.repair
#print axioms BarrierRoundTrip.Context.exchange
