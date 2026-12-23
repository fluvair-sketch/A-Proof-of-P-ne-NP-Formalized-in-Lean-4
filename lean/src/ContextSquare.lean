import ContextSound

/-! Fix k, amplify it just enough to inspect each column and all equalities.
The *root* of the report is fixed. Lack of a verified witness from a
subprefix gives a bona fide k-square at that very root, entirely below
the subprefix. No variable policy table occurs on the input. -/
namespace BarrierRoundTrip.Context
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

abbrev Row := SecondExchange.Board 7
abbrev I := Slot 7
abbrev Grid := Panel 7
abbrev Table (l : ℕ) := ↥(Palette.pool l) → I

def policy (l : ℕ) (t : Table l) : Policy 7 :=
  fun s => if h : s ∈ Palette.pool l then t ⟨s,h⟩ else none

def found (l : ℕ) (x : W) (r : Query) : Prop :=
  ∃ t : Table l, ∃ i : Fin 7, Follow.Ext r (run l (policy l t) x (packed r) i)

theorem sound {l : ℕ} {x : W} {r : Query} (ok : found l x r) : yes r := by
  obtain ⟨t,i,h⟩ := ok
  exact ⟨_,h⟩

/-- A finite, input-independent set of choices is evaluated by ordinary
polynomial time, even for negative flags. -/
theorem finite_all {T : Type} [Fintype T] {p : W → T → Prop}
    (h : ∀ i, FPPred (fun z => p z i)) : FPPred (fun z => ∀ i, p z i) := by
  suffices ∀ s : Finset T, FPPred (fun z => ∀ i ∈ s, p z i) from
    (this Finset.univ).of_iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (FPPred.const True).of_iff fun _ => by simp
  | @insert i s _ ih => exact ((h i).and ih).of_iff fun _ => by simp

theorem finite_any {T : Type} [Fintype T] {p : W → T → Prop}
    (h : ∀ i, FPPred (fun z => p z i)) : FPPred (fun z => ∃ i, p z i) :=
  (finite_all (p:=fun z i => ¬p z i) (fun i => (h i).not)).not.of_iff
    fun _ => by simp

theorem found_fp (l : ℕ) {x u a : W → W} (hx : x ∈ FP) (hu : u ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => found l (x z) (u z,a z)) := by
  unfold found
  exact finite_any fun t => finite_any fun i =>
    Board.ext_fp hu ha (run_fp l (policy l t) i hx (mem_FP_pair hu ha))

theorem blocked (l : ℕ) (x : W) (r : Query) (live : yes r) (miss : ¬found l x r) :
    ∃ A : Grid, Realizes r A ∧ ∀ i j, obs l x (A i) = obs l x (A j) := by
  have lose (d : Policy 7) : ¬safeAt l d x r := by
    intro safe
    let t : Table l := fun s => d s.val
    have use : safeAt l (policy l t) x r := by
      intro a legal
      have mem : obs l x a ∈ Palette.pool l := Palette.reported l _
      simpa only [policy,dif_pos mem,t] using safe a legal
    obtain ⟨i,h⟩ := solveAt (by decide : 0 < 7) l _ r live use
    exact miss ⟨t,i,h⟩
  have all : ∃ c, ∀ i : I, ∃ a : Row, Legal r a ∧ sole r a i ∧ obs l x a = c := by
    by_contra! avoid
    choose d hd using avoid
    apply lose d
    intro a legal only
    exact hd _ a legal only rfl
  obtain ⟨c,h⟩ := all
  choose A legal unique seen using h
  exact ⟨A,fun i => ⟨legal i,unique i⟩,fun i j => (seen i).trans (seen j).symm⟩

def underPrefix (p : W) (A : Grid) := ∀ i j, p <+: A i j

def recovers (k l : ℕ) := ∀ (q : Query) (p : W), q.2 <+: p → yes (q.1,p) →
    ¬found l (packed q) (q.1,p) → ∃ A : Grid, Square k q A ∧ underPrefix p A

theorem amplify (k : ℕ) : ∃ l ≥ k, recovers k l := by
  obtain ⟨l,ge,read⟩ := slot_level 7 k
  refine ⟨l,ge,fun q p pre live miss => ?_⟩
  obtain ⟨A,real,same⟩ := blocked l (packed q) (q.1,p) live miss
  have realQ : Realizes q A := by
    intro i
    obtain ⟨⟨n,b,h⟩,only⟩ := real i
    exact ⟨⟨n,b,fun j => ⟨pre.trans (h j).1,(h j).2⟩⟩,only⟩
  refine ⟨A,⟨realQ,lower_obs ge same,?_,fun i j => (read q _ _ (same i j)).1⟩,?_⟩
  · intro i a b e
    have eq := ((read q _ _ (same i a)).2 a b).mp e
    have ok := ((realQ a).2 a).mpr rfl
    rw [eq] at ok
    exact (((realQ a).2 b).mp ok).symm
  · intro i j
    obtain ⟨_,_,le⟩ := (real i).1
    exact (le j).1
end
end BarrierRoundTrip.Context

#print axioms BarrierRoundTrip.Context.found_fp
#print axioms BarrierRoundTrip.Context.amplify
