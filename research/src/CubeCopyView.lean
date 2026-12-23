import CubeCopyFP

/-! Observational equality of the copies is quantified over all check
words, not just a selected panel. This is stronger than equality of
the final K15 number. -/
namespace KnotRoundTrip.Next.Saturation.Copy
open Complexity Complexity.TM Complexity.CircuitCode CoastlineQ.Own
open Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {p u v r : W} {j H pad : ℕ} {M : TM j} {q : Polynomial ℕ}

def sameTests (p u v : W) := ∀ r, demand p u r ↔ demand p v r

theorem under (s : sameTests p u v) (T : Finset W) : restrictTo p u T=restrictTo p v T := by
  have e : passAll p u T ↔ passAll p v T :=
    forall_congr' fun x => forall_congr' fun _ => s x
  rw [restrictTo,restrictTo,propext e]

theorem same_full (s : sameTests p u v) (h : Contract q) : folded q p u=folded q p v := by
  have e : Crossing.Full p u ↔ Crossing.Full p v :=
    and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun _ => s r)
  rw [cellwise h,cellwise h,propext e]

theorem same_split (s : sameTests p u v) (l : u.length≤p.length^3) (k : v.length≤p.length^3) :
    Mask.split p u ↔ Mask.split p v := by
  rw [Mask.split_iff_exists,Mask.split_iff_exists,and_iff_right l,and_iff_right k]
  unfold sameTests at s
  simp only [s]

structure Display (p u v : W) (q : Polynomial ℕ) : Prop where
  old : u.length≤p.length^3
  new : v.length≤p.length^3
  bit : ∃ i, Needle.Flip u v i
  zero : read p u=false
  one : read p v=true
  same : sameTests p u v
  blanks : ¬demand p u (Head.automatic p)
  inside : ∀ T, restrictTo p u T=restrictTo p v T
  outside : folded q p u=normal true ∧ folded q p v=normal true

theorem page (h : Contract q) (go : M.qstart≠M.qhalt)
    (large : 131072≤(Shore.page M pad).length)
    (short : u.length≤(Shore.page M pad).length) :
    let p := Shore.page M pad
    let C := Mask.focused M pad u
    let y := pair p C.encode
    Display p (produce false y) (produce true y) q ∧
      (∀ b, sameTests p C.encode (produce b y)) ∧
      (∀ b, ∃ G, Bare.original M pad G ∧ G.encode=produce b y) ∧
      (Mask.split p (produce true y) ↔ Mask.split p C.encode) := by
  let p := Shore.page M pad
  let P := Select.packet M pad
  let C := Mask.focused M pad u
  let y := pair p C.encode
  have w := Shore.time_level M pad
  have wide := (Select.codec M pad).fit
  have high : u.length<Shore.span M pad := by omega
  have fee : Bare.original M pad C := Mask.minus_bill w (by omega) short wide
  have actual (b) : produce b y=(wrap (Coast.Native.width (Shore.span M pad)) C b).encode := by
    rw [show y=pair (Shore.page M pad) C.encode from rfl,generated,← w]
  have wf (b) : Bare.original M pad (wrap (Coast.Native.width (Shore.span M pad)) C b) :=
    price w large short wide b
  have budget (b) : (produce b y).length≤p.length^3 :=
    (congrArg List.length (actual b)).trans_le (wf b).2
  have map (b) : sameTests p C.encode (produce b y) := by
    intro z
    rw [actual]
    exact (all_tests (M:=M) (pad:=pad) fee.1 b z).symm
  have s : sameTests p (produce false y) (produce true y) :=
    fun r => (map false r).symm.trans (map true r)
  have no := Mask.head_always go high (Head.actual M pad)
  have block (b) : folded q p (produce b y)=normal true := by
    have bad : ¬Crossing.Full p (produce b y) :=
      fun g => no ((map b _).mpr (g.2 _ (Head.size (Head.actual M pad))))
    rw [cellwise h,decide_eq_true bad]
  refine ⟨⟨budget false,budget true,?_,readback p C false,readback p C true,s,
    mt (map false _).mpr no,under s,block false,block true⟩,map,
    fun b => ⟨_,wf b,(actual b).symm⟩,(same_split (map true) fee.2 (budget true)).symm⟩
  rw [actual,actual]
  exact ⟨_,one ..⟩

end
end KnotRoundTrip.Next.Saturation.Copy
