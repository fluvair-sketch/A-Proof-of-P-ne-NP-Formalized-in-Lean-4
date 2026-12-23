import CubeByte

/-! Both seven-bit candidates are genuinely invalid even on a positive
loop page. The one-bit exchange never needs a hidden source or an
oracle. Its full K15 word is independent of the packet's answer. -/
namespace KnotRoundTrip.Next.Saturation.Byte
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand defend)
open Drop
open scoped Classical
noncomputable section
variable {P : Packet} {j pad : ℕ} {M : TM j} {r : W} {R : W → W} {q : Polynomial ℕ}

theorem end_row (P : Packet) (codec : Stop.Codec P) :
    ∃ r∈rows P, ¬clears P.D P.w P.d P.cfg P.state (tiny true) r := by
  let a : Addr := Tickets.two (.work 0) (.out 1)
  let s : Meta P.D.toTM.Q := ⟨P.D.toTM.qhalt,0,0,0⟩
  let v : Ink := fun _ => Γ.one
  have little : 1<2^P.w := Nat.one_lt_two_pow (Nat.ne_of_gt ((Nat.zero_le _).trans_lt codec.fit))
  have bound : ∀ i, addressAtMost (2^P.w-1) (a i) := by
    intro i
    fin_cases i
    · exact Nat.zero_le _
    exact Nat.le_sub_one_of_lt little
  obtain ⟨r,t,d⟩ := Stop.spelling codec 0 s a v bound
  refine ⟨r,t,?_⟩
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P (tiny true)) r=true
  have act : Stop.clip P.w 0≤P.d ∧ (Stop.project P.w s).state=P.D.toTM.qhalt ∧
      distinctB a=true ∧ dangerB a v=true :=
    ⟨(Stop.clipLe _ _).trans (Nat.zero_le _),rfl,
      (distinctB_correct _).mpr (by
        intro i j e
        fin_cases i <;> fin_cases j <;> first | rfl | contradiction),
      (dangerB_correct _ _).mpr ⟨1,rfl,rfl⟩⟩
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ d]
  simp only [testTrial,ite_eq_left act,constant]
  exact Bool.false_ne_true

theorem bad (M : TM j) (pad : ℕ) (b : Bool) :
    ¬Coast.Good Shore.body Shore.width (Shore.page M pad) (tiny b).encode := by
  let P := Select.packet M pad
  intro ok
  cases b with
  | false =>
    have a := Head.actual M pad
    have see := (Head.code_read a).mp (ok _ (Head.size a))
    exact Bool.false_ne_true ((constant P false 0 (viewMeta P.cfg) (Head.startPair P)
      (Staged.initial P (Head.startPair P))).symm.trans see)
  | true =>
    obtain ⟨u,w,m⟩ := end_row P (Select.codec M pad)
    exact m ((Head.test_iff M pad _ u).mp (ok u
      (w.trans (Shore.packet_length _ _).symm)))

theorem spin (a : Crossing.contest R) (M : TM j) (pad : ℕ) (b : Bool) :
    let p := Shore.page M pad
    let y := defend R p (tiny b).encode
    y.length=Shore.width p ∧ ¬demand p (tiny b).encode y ∧
      side y=b ∧ route y=(tiny (!b)).encode := by
  have v : Shore.page M pad∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  let y := defend R (Shore.page M pad) (tiny b).encode
  have miss := (a _ v _).mp (bad M pad b)
  have h : side y=b := by
    have ne : (!side y)≠b := by
      intro e
      have pass := serve M pad y
      rw [route,e] at pass
      exact miss.2 pass
    exact (by decide : ∀ s t : Bool, (!s)≠t → s=t) _ _ ne
  exact ⟨miss.1,miss.2,h,by change route y=_;rw [route,h]⟩

theorem same_word (h : Contract q) (M : TM j) (pad : ℕ) (b : Bool) :
    output (folded q (Shore.page M pad) (tiny b).encode)=0xd93 := by
  have k : ¬Crossing.Full (Shore.page M pad) (tiny b).encode := fun v => bad _ _ _ v.2
  rw [cellwise h,decide_eq_true k]
  exact words.2

end
end KnotRoundTrip.Next.Saturation.Byte
