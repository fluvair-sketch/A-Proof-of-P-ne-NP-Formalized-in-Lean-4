import ThirdSquare

/-! Second weaving on the literal anchor of the third one. Internal
witness freedom is present at the input where the set of competing
public answers will eventually become empty. The same two witnesses
work for every allowed ReturnChoice history and every horizon. -/
namespace Elevator.Third
open Complexity BarrierRoundTrip OpenRail RingPlay
open scoped Classical
noncomputable section

def internal (y a : Bits) :=
  Static.valid y a ∧
  ∃ u v, Circuit.uniformPath y a u ∧ Circuit.uniformPath y a v ∧
    Circuit.phase u=false ∧ Circuit.phase v=true ∧
    u.length=v.length ∧ Stars.owner y u=a ∧ Stars.owner y v=a ∧
    (∀ n, 0<n → ¬Circuit.sharedRing y a n) ∧
    ∀ f : ReturnChoice.Script, ReturnChoice.allowed f → ∀ z : Seed, ∀ n : ℕ, 0<n →
      let m := ReturnChoice.choose f
      let x := RingPlay.wire m z n (Circuit.phase u)
      let x' := RingPlay.wire m z n (Circuit.phase v)
      RingPlay.Valid n (Circuit.phase u) x (rung m z) ∧
      RingPlay.Valid n (Circuit.phase v) x' (rung m z) ∧
      (∀ j, 0<j → j≤n →
        logLine m z n (Circuit.phase u) (f j).1 (f j).2=
        logLine m z n (Circuit.phase v) (f j).1 (f j).2) ∧
      (∀ d, x n d=x' n d ↔ d=m n)

def escapes (y a : Bits) :=
  ∀ G, Circuit.Compile G →
    (∀ σ, Circuit.cycle σ → Circuit.splitAt G σ y a) ∧
    (∃ d, Circuit.area G y a d) ∧
    ∀ d, Circuit.area G y a d → ∀ b : Bool,
      let z := Circuit.diagPort b
      let u := Circuit.diagPort (!b)
      d z=b ∧ d u=(!b) ∧ Stars.live (G y) (Circuit.key a (d z) z) ∧
      Stars.live (G y) (Circuit.key a (d u) u) ∧
      Thread.escapes (G y) (Circuit.sheet b (!b)) (Circuit.key a b z)

theorem actual_anchors (a : Bits) (len : a.length=2) :
    internal anchor a ∧ escapes anchor a ∧
    Circuit.completeAt side a ∧ Circuit.completeAt later a := by
  obtain ⟨v,s,c⟩ := (legal true true).2 a len
  have mix : Circuit.twoSides anchor a := s.mpr ⟨rfl,rfl⟩
  have bad : ¬Circuit.completeAt anchor a := fun e => Bool.false_ne_true (c.mp e)
  refine ⟨⟨v,Circuit.hidden v bad⟩,fun G g => ?_,((legal false true).2 a len).2.2.mpr rfl,
    ((legal true false).2 a len).2.2.mpr rfl⟩
  refine ⟨fun _ h => (Circuit.local_split g h v).mpr bad,
    Circuit.per_site g v,fun d ok b => ?_⟩
  obtain ⟨hz,hu,_,_,l,r,p⟩ := Circuit.cross_obligation g v mix d ok b
  rw [hz,hu] at p
  exact ⟨hz,hu,l,r,p⟩

theorem coexist {n : ℕ} {M : TM n} (ok : CorrectOnFour M) :
    (∀ a : Bits, a.length=2 → internal anchor a ∧ escapes anchor a) ∧
    ∃ k, arrival M anchor 953 k ∧
      (∀ t, defended M t ↔ t<k) ∧
      (∀ t, M.halted (run M anchor t) → ¬defended M t) ∧
      (∀ a : Bits, a.length=2 → Circuit.completeAt side a ∧ Circuit.completeAt later a) := by
  obtain ⟨_,k,_,h,_⟩ := forced_events ok
  exact ⟨fun a p => ⟨(actual_anchors a p).1,(actual_anchors a p).2.1⟩,k,h,holds_until h,
    fun t stop d => (not_lt.mpr (delay ok h stop).le) ((holds_until h t).mp d),
    fun a p => (actual_anchors a p).2.2⟩

end
end Elevator.Third
#print axioms Elevator.Third.actual_anchors
#print axioms Elevator.Third.coexist
