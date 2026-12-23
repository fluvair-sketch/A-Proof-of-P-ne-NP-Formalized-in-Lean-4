import OwnCubeExtensionLeaf

/-! Exact raw-read cost on the center and any selected survivors.
The formulas and readers at context nodes may be fixed in advance.
No agreement on inputs outside this set is asserted. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next
open Feedback.Native
open Port
open scoped Classical
noncomputable section

variable {E r h : ℕ} (b : Board E) {R : W → W}

theorem joint_lower (s : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (U : Finset (Slot E)) (p : Dialogue Bool r h) (ok : Joint b U R p) :
    U.card+1≤2^h*(r+1) := by
  apply augmented b U p (fun i m => (ok.2 i m).trans (b.forced audit i))
  intro i _ e
  have bad : ¬Coast.Good Shore.body Shore.width b.page b.base :=
    fun g => no ((Shore.original _).mpr ⟨b.valid,b.base,s.short,g⟩)
  have fail := (audit _ b.valid b.base).mp bad
  have answer : defend R b.page b.base=b.row i := ok.1.symm.trans e
  have passed := s.pass i
  rw [←answer] at passed
  exact fail.2 passed

/-- Scan the selected raw addresses and return the center answer
if no flipped site is encountered. The same tree is legal for every
reader and formula since it makes no context queries. -/
theorem scan (audit : Crossing.contest R) (U : Finset (Slot E)) (r : ℕ)
    (le : U.card≤r) :
    ∃ p : Dialogue Bool r 0, Joint b U R p ∧ ∀ Q φ, Legal Q φ p := by
  induction r generalizing U with
  | zero =>
    have e : U=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    subst U
    exact ⟨.stop (defend R b.page b.base),⟨rfl,by simp⟩,fun _ _ => trivial⟩
  | succ r ih =>
    by_cases nonempty : U.Nonempty
    · obtain ⟨k,mem⟩ := nonempty
      obtain ⟨p,⟨base,hit⟩,legal⟩ := ih (U.erase k) (by rw [Finset.card_erase_of_mem mem];omega)
      let next := fun a : Option Bool =>
        if a=some false then (Dialogue.stop (r:=r) (h:=0) (b.row k)) else p
      refine ⟨.read (b.site k) next,⟨?_,?_⟩,?_⟩
      · rw [Dialogue.call,Dialogue.run,(b.single k).2.2.1]
        exact base
      · intro i l
        rw [Dialogue.call,Dialogue.run]
        dsimp only [next]
        by_cases e : i=k
        · rw [ite_eq_left (b.probe.mpr e),e]
          exact (b.forced audit k).symm
        rw [ite_eq_right (mt b.probe.mp e)]
        exact hit _ (Finset.mem_erase.mpr ⟨e,l⟩)
      intro Q φ o
      unfold next
      split
      · trivial
      exact legal Q φ
    exact ⟨.stop (defend R b.page b.base),⟨rfl,fun i m => (nonempty ⟨i,m⟩).elim⟩,fun _ _ => trivial⟩

theorem pure_reads (audit : Crossing.contest R) (U : Finset (Slot E)) :
    ∃ p : Dialogue Bool U.card 0, Joint b U R p ∧ ∀ Q φ, Legal Q φ p :=
  scan b audit U _ le_rfl

theorem pure_iff (s : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (U : Finset (Slot E)) (r : ℕ) :
    (∃ p : Dialogue Bool r 0, Joint b U R p) ↔ U.card≤r := by
  constructor
  · rintro ⟨p,ok⟩
    have l := joint_lower b s no audit U p ok
    rw [pow_zero,one_mul] at l
    exact Nat.le_of_succ_le_succ l
  intro l
  obtain ⟨p,ok,_⟩ := scan b audit U r l
  exact ⟨p,ok⟩

/-- At exact capacity no dialogue with the old raw allowance
can work, irrespective of legality. Adding one read suffices and
keeps the old legality requirement unchanged. -/
theorem compensation (s : Center b) (no : b.page∉Shore.Q) (audit : Crossing.contest R)
    (U : Finset (Slot E)) (p : Dialogue Bool r h) (old : Fits b U p)
    {Q : W → W → Bool} {φ : W} (legal : Legal Q φ p)
    (full : U.card=2^h*(r+1)) (d : ℕ) :
    (∃ q : Dialogue Bool (r+d) h, Joint b U R q ∧ Legal Q φ q) ↔ 0<d := by
  constructor
  · rintro ⟨q,ok,_⟩
    have strict := joint_lower b s no audit U q ok
    by_contra! low
    rw [Nat.eq_zero_of_le_zero low,Nat.add_zero,←full] at strict
    omega
  intro pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.add_succ,Nat.add_comm r n]
  exact ⟨_,extend_joint b U audit p old n,(extend_legal b _ _ _ Q φ).mpr legal⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.joint_lower
#print axioms CoastlineQ.Own.Cube.pure_reads
#print axioms CoastlineQ.Own.Cube.pure_iff
#print axioms CoastlineQ.Own.Cube.compensation
