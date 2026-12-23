import CubeLastBit

/-! Exact local tariff including a common centre.  The centre output is
a prescribed new row.  The same fixed public formula is used throughout.
The tree may depend on the board and the desired centre answer. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity CoastlineQ.Own.Port PNP.Replay
open Feedback.Native
open scoped Classical
noncomputable section
variable {E r h : ℕ} (b : Board E) {q : PNP.Transfer.Reader} {u : W}

theorem spare (gap : 2^E<2^h*(r+1)) :
    (∃ s, r=s+1 ∧ 2^E≤2^h*(s+1)) ∨ (∃ k, h=k+1 ∧ 2^E≤2^k*(r+1)) := by
  by_cases split : E<h
  · right
    refine ⟨h-1,by omega,?_⟩
    exact (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show E≤h-1 by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  left
  have e : 2^E=(2:ℕ)^h*2^(E-h) := by rw [←pow_add,Nat.add_sub_of_le (by omega : h≤E)]
  rw [e] at gap
  have narrow := Nat.lt_of_mul_lt_mul_left gap
  have pos := Nat.two_pow_pos (E-h)
  refine ⟨r-1,by omega,?_⟩
  rw [e]
  exact Nat.mul_le_mul_left _ (by omega)

def joined (q : PNP.Transfer.Reader) (r h : ℕ) (u : W) :=
  ∃ d : Dialogue Bool r h, b.solves q.answers d ∧ d.call b.base=u

theorem fit_extra (solver : Fill.solvesAll q) (gap : 2^E<2^h*(r+1)) (u : W) :
    joined b q r h u := by
  rcases spare gap with ⟨s,rfl,k⟩|⟨k,rfl,t⟩
  · obtain ⟨d,good⟩ := (exact_local b solver s h).mpr k
    exact raw_last b d good u
  obtain ⟨d,good⟩ := (exact_local b solver r k).mpr t
  exact ask_last b solver d good u

theorem threshold (solver : Fill.solvesAll q) (outside : ∀ i, u≠b.row i) :
    joined b q r h u ↔ 2^E<2^h*(r+1) := by
  constructor
  · rintro ⟨d,ok,center⟩
    refine lt_of_le_of_ne (Dialogue.trade b d ok.2) fun same => ?_
    obtain ⟨i,hit⟩ := base b d same ok.2
    exact outside i (center.symm.trans hit)
  exact fun small => fit_extra b solver small _

theorem honest_threshold {R : W → W} (solver : Fill.solvesAll q)
    (pass : clear b) (invalid : ¬full b b.base) (audit : Crossing.contest R) :
    joined b q r h (defend R b.page b.base) ↔ 2^E<2^h*(r+1) := by
  apply threshold b solver
  intro i eq
  have no : ¬Coast.Good Shore.body Shore.width b.page b.base :=
    fun y => invalid ⟨b.valid,base_price b,y⟩
  exact ((audit b.page b.valid _).mp no).2
    (eq.symm ▸ pass i : demand b.page b.base (defend R b.page b.base))

def checked (q : PNP.Transfer.Reader) (r h : ℕ) :=
  ∃ d : Dialogue Bool r h, b.solves q.answers d ∧
    (¬ Coast.Good Shore.body Shore.width b.page b.base ↔
      Coast.Miss Shore.body Shore.width b.page b.base (d.call b.base))

theorem iff_at_equality (solver : Fill.solvesAll q) (pass : clear b)
    (balance : 2^E=2^h*(r+1)) : checked b q r h ↔ full b b.base := by
  constructor
  · rintro ⟨d,ok,test⟩
    obtain ⟨i,h⟩ := base b d balance ok.2
    refine ⟨b.valid,base_price b,Classical.byContradiction fun g => ?_⟩
    exact (test.mp g).2 (h.symm ▸ pass i : demand b.page b.base (d.call b.base))
  intro yes
  obtain ⟨d,g⟩ := (exact_local b solver r h).mpr balance.le
  exact ⟨d,g,fun a => False.elim (a yes.2.2),fun m => fun k => m.2 (k _ m.1)⟩

end
end KnotRoundTrip.Next.Saturation
