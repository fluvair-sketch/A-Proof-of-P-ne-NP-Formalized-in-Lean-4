import OwnMenuEvent
import OwnMenuLanguage

/-! A singleton enable bit implements simultaneous authorization of
both ordered queries. The condition is imposed at the byte level. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j d n B s t : ℕ} (A : TM j) (q : (machine A).toTM.Q)

structure Mark (d s : ℕ) : Prop where
  mask : U (Shore.page A d)=pin q.val
  probe : ∀ dir, F dir (pair (Shore.page A d) (List.replicate q.val false))=key A d s q dir

theorem mark (T : ℕ → ℕ) {y : Bits}
    (e : Shore.page A d=inputAt A T (pin q.val) n y)
    (small : (moment A T n).size≤n) (cost : Tag.cost A (Contest.elapsed A T n)≤n)
    (len : (Shore.page A d).length=n) : Mark A q d (moment A T n) := by
  have w := word A T e
  refine ⟨?_,fun dir => ?_⟩
  · rw [w,read]
  rw [hit A _ _ _ _ q dir w (cost.trans_eq len.symm) (small.trans_eq len.symm),key,Shore.time_level]

theorem test {C : RawCircuit} (h : Mark A q d s) :
    trial U F (Shore.page A d) C.encode ↔
      ∃ dir, Binary.observe C (key A d s q dir)=false := by
  constructor
  · intro reject
    have bad := reject q.val (by rw [h.mask,pinned])
    rw [h.probe,h.probe,Select.absent_iff,Select.absent_iff] at bad
    exact bad.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  rintro ⟨dir,bad⟩ i hi
  rw [h.mask,pinned] at hi
  subst i
  rw [h.probe,h.probe,Select.absent_iff,Select.absent_iff]
  cases dir
  · exact .inl bad
  exact .inr bad

theorem impossible (m : Mark A q d s) (print : Contest.Printed A d t)
    {z : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn s (Finish.checkpoint A d) z)
    (state : z.state=q) (event : RealAuthor.Event A z)
    (le : s≤Contest.last A d t) : ¬ job U F B (Shore.page A d) := by
  rintro ⟨_,code,_,keep,bad⟩
  obtain ⟨G,rfl⟩ := Select.extract A d code keep
  obtain ⟨dir,no⟩ := (test A q m).mp bad
  exact Bool.false_ne_true (no.symm.trans (present A d print path event state keep le dir))

def Authorize (d s B : ℕ) :=
  ∀ C : RawCircuit, C.encode.length≤B → Contest.passes (Shore.page A d) C.encode →
    ∀ dir, Binary.observe C (key A d s q dir)=true

theorem authorize (m : Mark A q d s) (no : ¬ job U F B (Shore.page A d)) :
    Authorize A q d s B := by
  intro C low keep dir
  apply Bool.eq_true_of_not_eq_false
  intro reject
  exact no ⟨NativeSafety.uniformCompactDomain_own A d,C.encode,low,keep,
    (test A q m).mpr ⟨dir,reject⟩⟩

theorem grant (go : Author.emits A q) (h : Authorize A q d s B)
    (C : RawCircuit) (valid : candidate (Select.packet A d) C)
    (low : Contest.penalty (Shore.page A d).length C.encode.length≤B) :
    ∀ dir, Binary.observe C (key A d s q dir)=true := by
  obtain ⟨G,cost,keep,same⟩ := Select.lift A d C valid
  intro dir
  exact (same s (metaAt A q) (addr j dir) (ink (Shore.page A d) dir) (live A go)).symm.trans
    (h G (cost.trans low) keep dir)

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.impossible
#print axioms CoastlineQ.Own.Menu.authorize
#print axioms CoastlineQ.Own.Menu.grant
