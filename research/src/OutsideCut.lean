import FreshKernel

/-! # One external field value for a packet of eight native tests

The word of observed differences is tested on all decoders of one
joint report. This test is exact even if some entries are repeated. No
claim of independent information is made for repeated entries.
-/
namespace OutsideCut
open Weave.OddCube Weave.Cauchy LivePairs CheckedMenu FullExterior
open scoped Classical
noncomputable section

abbrev Board := Corner → LivePairs.Pair

def col (a : Board) (g : Query → Bool) : Filling :=
  fun i => bitXor (g (a i).1) (g (a i).2)

def zeroOn (a : Board) {I : Type} (s : Query → I) :=
  ∀ d : I → Bool, encode (col a (d ∘ s))=0

theorem detects {a : Board} {g : Query → Bool} :
    encode (col a g)=0 ↔ ∀ i, g (a i).1 = g (a i).2 := by
  rw [show encode (col a g)=0 ↔ _ from CauchyDrop.zero_iff _]
  simp [col,bitXor]

theorem joint {I : Type} (a : Board) (s : Query → I) :
    zeroOn a s ↔ ∀ i, s (a i).1=s (a i).2 := by
  constructor
  · intro h i
    have p := detects.mp (h (fun t => decide (t=s (a i).2))) i
    simpa using p
  · intro h d;apply detects.mpr;intro i;simp [h]

def target (q : Query) := decide (yes q)

theorem picked (a : Board) : encode (col a target)≠0 ↔
    ∃ i, opp (a i) ∨ opp ((a i).2,(a i).1) := by
  rw [Ne,detects,not_forall]
  apply exists_congr;intro i
  simp only [opp,target,decide_eq_decide]
  tauto

def certificate (k : ℕ) := ∃ a : Board, zeroOn a (view k) ∧ encode (col a target)≠0

theorem at_level (k : ℕ) : certificate k ↔ ∃ p : LivePairs.Pair, opp p ∧ LivePairs.same k p := by
  constructor
  · rintro ⟨a,e,t⟩
    obtain ⟨i,h|h⟩ := (picked _).mp t
    · exact ⟨a i,h,(joint a _).mp e i⟩
    · exact ⟨_,h,((joint a _).mp e i).symm⟩
  · rintro ⟨p,h,e⟩
    exact ⟨fun _ => p,(joint _ _).mpr (fun _ => e),(picked _).mpr ⟨origin,Or.inl h⟩⟩

theorem full : (∀ k, certificate k) ↔ ∃ u v, opposed u v := by
  rw [← DefectStream.opposite,LivePairs.levels]
  exact forall_congr' at_level

/-- The positive-only version encodes actual misses, not guessed truth. -/
def missWord (s : Finset Program) (a : Corner → Query) :=
  encode (fun i => decide (miss s (a i)))

theorem allEight (s : Finset Program) (a : Corner → Query) :
    missWord s a=1 ↔ ∀ i, miss s (a i) := by
  change CauchyDrop.pack _ = 1 ↔ _
  rw [CauchyDrop.one_iff];simp

theorem meter (s : Finset Program) (a : Corner → Query) (w : Corner → CheckedMenu.Word)
    (verified : ∀ i, Follow.Ext (a i) (w i)) :
    missWord s a=1 ↔ ∀ i x, EightWitness.mark s (a i) (w i) x := by
  rw [allEight]
  exact ⟨fun m i x => (EightWitness.operational _ _ _ _).mpr ⟨m i,verified i⟩,
    fun ok i => ((EightWitness.operational _ _ _ _).mp (ok i SelfClock.zero)).1⟩
end
end OutsideCut
