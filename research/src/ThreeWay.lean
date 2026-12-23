import Braided

/-! # A realized test for the weaker, two-choice rule

One old formula is used at all three input positions. No single named
successor is available to all of them, although *any two* can be coupled.
The opposition itself can be kept at every later clock stage.
-/
namespace ThreeWay
open DescentLaw Braided Overlap LivePairs LiveFork
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

def root : Word := [false,true,false]
def row (p : Word) : Query := (ForcedWord.board root,p)

theorem start : Clash (space 1) (name 1) := by
  have l : row [] ∈ space 1 := ⟨root,[],one_dvd _,by decide,⟨root,rfl⟩,rfl⟩
  have r : row [false] ∈ space 1 := ⟨root,[false],one_dvd _,by decide,⟨[true,false],rfl⟩,rfl⟩
  refine ⟨_,l,_,r,?_,?_,?_⟩
  · exact ForcedWord.force root [] false ⟨[true,false],rfl⟩
  · exact ForcedWord.force root [false] true ⟨[false],rfl⟩
  · rw [report (by decide) l,report (by decide) r];rfl

theorem recurrent (i : ℕ) : Clash (space (3^i)) (name (3^i)) := by
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact (turn _ (Nat.pow_pos (by decide))).carry ih

/-- Failure is for choices from these two allowed successors, not for
unrestricted, differently designed encodings. -/
theorem no_common : ¬ ∃ d : ℕ → ℕ, ∀ q ∈ space 1,
    d (name 1 q) ∈ names (options 1) (name 3) q := by
  rintro ⟨d,h⟩
  have hit (p : Word) (hp : p <+: root) (len : p.length < root.length) :
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ 2 ∧ (t + p.length) % 3 = d 0 := by
    have valid : row p ∈ space 1 := ⟨root,p,one_dvd _,len,hp,rfl⟩
    obtain ⟨y,⟨t,lo,hi,eq⟩,e⟩ := h _ valid
    subst y
    have hz : name 1 (row p) = 0 := by rw [report (by decide) valid,Nat.mod_one]
    rw [hz] at e
    have read := phase (by decide : 0 < 1) valid hi
    rw [Nat.one_mul] at read
    exact ⟨t,lo,hi,read.symm.trans e⟩
  obtain ⟨i,il,ih,e⟩ := hit [] ⟨root,rfl⟩ (by decide)
  obtain ⟨j,jl,jh,f⟩ := hit [false] ⟨[true,false],rfl⟩ (by decide)
  obtain ⟨k,kl,kh,g⟩ := hit [false,true] ⟨[false],rfl⟩ (by decide)
  simp only [List.length_cons,List.length_nil] at e f g
  omega

theorem strict :
    Turn (space 1) (space 3) (name 1) (name 3) (options 1) ∧
    ¬ ∃ E : Query → Query, (∀ q ∈ space 1, E q ∈ options 1 q) ∧
      Law (space 1) (name 1) (name 3) E := by
  refine ⟨turn _ (by decide),?_⟩
  rintro ⟨E,allowed,h⟩
  obtain ⟨d,ok⟩ := h.read
  exact no_common ⟨d,fun q hq => ⟨E q,allowed q hq,ok q hq⟩⟩

/-- The same explicit P bit still separates all emitted forced arms. -/
theorem localized (m : ℕ) (x : Query) (hx : x ∈ space m) (b : Bool) (h : Forced x b) :
    FixedTests.packed x ∈ Lookup.test ↔ b = true := by
  obtain ⟨s,p,_,_,_,rfl⟩ := hx
  exact Lookup.reads _ _ _ h
end
end ThreeWay
