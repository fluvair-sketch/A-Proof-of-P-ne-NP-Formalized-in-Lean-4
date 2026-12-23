import CubeFieldBits
import CubeLinearProbe

/-! Active INIT families are subcubes at the literal native addresses.
Only semantic row classes count as different failures. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own Coast.Native Feedback.Native
open scoped Classical
noncomputable section
variable {w m j pad : ℕ} {x y : W} {M : TM j} {C : RawCircuit}
variable {D : Index (Shore.span M pad) → RawCircuit}

theorem decoded {Q : Type} {state : ℕ → Option Q} {a : Addr}
    (h : x.length=trialBitLength 2 w) :
    decodeTrialBits (k:=2) w state x=some (.initial a) ↔
      readNatField x 0 2=0 ∧ initialAddr (k:=2) w x=a := by
  constructor
  · intro e
    refine ⟨?_,(decoded_initial_addr state x a e).symm⟩
    unfold decodeTrialBits at e
    split at e
    · contradiction
    dsimp only at e
    split at e
    all_goals first | assumption | contradiction | skip
    all_goals cases hs : state (readNatField x (2+w) w) <;> simp [hs,Option.bind] at e
  rintro ⟨tag,rfl⟩
  unfold decodeTrialBits
  simp only [h,ne_eq,not_true_eq_false,ite_false,tag]
  rfl

theorem fixbits {P : CoastlineQ.Quant.Packet} {a : Addr}
    (h : x.length=trialBitLength 2 P.w) (l : y.length=trialBitLength 2 P.w)
    (v : names P a y) :
    names P a x ↔ ∀ i, visible P.w i → x[i]?=y[i]? := by
  obtain ⟨tag,addr⟩ := (decoded l).mp v
  have eq := h.trans l.symm
  have tagEq : readNatField x 0 2=0 ↔ readNatField x 0 2=readNatField y 0 2 := by rw [tag]
  rw [names,decoded h,tagEq,←addr,field eq,addresses_iff h eq]
  constructor
  · rintro ⟨t,d⟩ i (a|⟨b,c⟩)
    · exact t i (Nat.zero_le _) a
    exact d i b c
  exact fun f => ⟨fun i _ k => f i (.inl k),fun i s t => f i (.inr ⟨s,t⟩)⟩

def marked (w m : ℕ) := Finset.univ.filter (fun i : Fin m => visible w i.val)

theorem projection (u v : Fin m → Bool) :
    (∀ i, visible w i → (word u)[i]?=(word v)[i]?) ↔
      Read.agrees (marked w m) v u := by
  constructor
  · intro h i mem
    have e := h i.val (Finset.mem_filter.mp mem).2
    simpa [word] using e
  intro h i vis
  by_cases t : i<m
  · have e := h ⟨i,t⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vis⟩)
    simp [word,t,e]
  simp [word,t]

set_option maxHeartbeats 800000 in
theorem shape (g : Family M pad C D) : Read.shaped (surface M pad D) := by
  intro i
  let P := Select.packet M pad
  let L := Shore.width (Shore.page M pad)
  let y := row i
  have len : y.length=L := (Head.frame_size _ _ _).trans (Shore.packet_length M pad).symm
  let v := Feedback.Native.take L y
  have same : word v=y := raw len
  have key : names P (target i) (word v) := same.symm ▸ encoded P i
  have size (a : Fin L → Bool) : (word a).length=trialBitLength 2 P.w :=
    (nbits a).trans (Shore.packet_length M pad)
  refine ⟨marked P.w L,v,?_⟩
  funext z
  rw [surface,view,Read.cylinder]
  apply decide_eq_decide.mpr
  exact not_not.symm.trans (not_congr ((g.rows i (word z)).trans
    ((fixbits (size z) (size v) key).trans (projection z v))))

end
end KnotRoundTrip.Next.Saturation.Wide
