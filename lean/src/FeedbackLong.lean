import FeedbackTruncate
import FeedbackList
import OwnFinish

/-! Independently of whether the terminal answer agrees with Q, any physical execution longer than the interpolation limit gives a single cubic code for every supplied batch of at most that many actual rows. Each batch can choose its own missing transition time. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Slice
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {D : TMDesc} {B w d i t T N : ℕ} {c f : Cfg 1 D.toTM.Q}
variable {state : ℕ → Option D.toTM.Q}

theorem replay {S : Finset Coast.Native.Bits} (v : D.w<w)
    (b : metaAtMost B (viewMeta c)) (q : B+d<2^w) (e : w=2*N+3) (l : 1024≤N)
    (run : D.toTM.reachesIn T c f) (time : limit N<T) (size : S.card≤limit N) :
    ∃ C : RawCircuit, C.encode.length≤N^3 ∧ ∀ r∈S, clears D w d c state C r := by
  let labels := S.image (index (D:=D) w state)
  have m : labels.card < (Finset.range T).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le.trans size).trans_lt time
  obtain ⟨u,p,h⟩ := Finset.exists_mem_notMem_of_card_lt_card m
  let R := truncated D w c u
  have ok (r : Coast.Native.Bits) (x : r∈S) : check D w d c state R r=true :=
    passes b q v run (Finset.mem_range.mp p) r
      (fun t => h (Finset.mem_image.mpr ⟨r,x,t⟩))
  have pick (r : Coast.Native.Bits) : ∃ y : Coast.Native.Bits, y.length=width w ∧
      ∀ G : Coast.Native.Bits → Bool, G y=R y → r∈S → check D w d c state G r=true := by
    by_cases a : r∈S
    · obtain ⟨y,s,k⟩ := one_row r (ok r a)
      exact ⟨y,s,fun G e _ => k G e⟩
    exact ⟨List.replicate _ false,List.length_replicate,fun _ _ b => (a b).elim⟩
  choose g len accepts using pick
  have good : ∀ x∈S.image g, x.length=width w := by
    intro x t;obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp t;exact len _
  obtain ⟨pos,price⟩ := fee l
  obtain ⟨C,_,a,b⟩ := Coast.Table.fit _ (by unfold width;omega) _ R good
    (Finset.card_image_le.trans size) pos
  rw [show width w=14*N+27 by unfold width;omega] at a
  refine ⟨C,a.trans price,fun r t => ?_⟩
  let G := fun y : Coast.Native.Bits => (C.eval? y).getD false
  have k : G (g r)=R (g r) := by
    simp only [G,b _ (Finset.mem_image_of_mem _ t),Option.getD_some]
  exact accepts r G k t

theorem early {j pad : ℕ} (A : TM j) (h : 1024≤(Shore.page A pad).length)
    {v : Cfg j A.Q} (run : A.reachesIn t (A.initCfg (Shore.page A pad)) v)
    (finish : A.halted v) (long : (Shore.page A pad).length≤t) :
    Shore.all_fit (Shore.page A pad) := by
  intro S u
  let D := machine A
  let n := (Shore.page A pad).length
  let desc := encodeDesc D
  let B := NativeSafety.compactPacketRadius 2 desc (Shore.total A pad)
  have b : metaAtMost B (viewMeta (rawCompilerCheckpoint A (Shore.suffix pad))) :=
    NativeSafety.fixedNativeRadius_heads A 2 (Shore.suffix pad)
  have l : B+Shore.lengthBound A pad<2^(Shore.span A pad) :=
    (NativeSafety.uniformShortClock_fits D.w 2 desc (Shore.total A pad)).1
  obtain ⟨y,p,_⟩ := Finish.all_run A pad run finish
  have big : limit n<Finish.elapsed A pad t-1+max 1 v.input.head := by
    have a : n*n ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul long long
    have k : n*Nat.sqrt n≤n*n := Nat.mul_le_mul_left _ (Nat.sqrt_le_self _)
    have m : 1≤6*(j+1) := by omega
    have f : t^2≤6*(j+1)*t^2 := Nat.le_mul_of_pos_left _ m
    unfold limit Finish.elapsed Finish.duration;omega
  have wide : D.w<Shore.span A pad := Nat.lt_of_succ_le (le_max_left _ _)
  obtain ⟨C,w,g⟩ := replay (D:=D) (state:=nativeTrialDecodeState D) wide b l
    (Shore.time_level _ _) h p big u
  exact ⟨_,w,fun r e => (Shore.worker _ _ _ _).trans (congrArg (fun t => [t]) (g r e))⟩
end Slice

end
end KnotRoundTrip.Next.Feedback
