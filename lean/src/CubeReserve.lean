import CubeSeparate

/-! Exact cost of demanding all reserved physical rows on a strict
subpanel. The full middle page and the entire program are public.
All contexts must be valid suffix questions on the one fixed subpanel
formula. No restriction is put on their length. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity CoastlineQ.Own.Port PNP.Replay
open Feedback.Native
open scoped Classical
noncomputable section
variable {E F r h : ℕ} (b : Board F) (ι : Slot E ↪ Slot F)
variable {q : PNP.Transfer.Reader} {u : W}

def across (q : PNP.Transfer.Reader) (u : W) (r h : ℕ) :=
  ∃ d : Dialogue Bool r h, Legal q.answers (panel b ι).commonCNF.encode d ∧
    d.call b.base=u ∧ ∀ i, d.call (b.codes i).encode=b.row i

def toll (E F h : ℕ) := if h=0 then 2^F else 2^F-2^E

theorem reserve_lower (sol : Fill.solvesAll q) (out : ∀ i, u≠b.row i)
    (act : across b ι q u r h) : toll E F h≤r := by
  obtain ⟨d,legal,a,ok⟩ := act
  unfold toll
  split
  · rename_i zero
    subst h
    have t := strict b b.base d Finset.univ (fun i _ => ok i) (fun _ _ => rfl)
      (fun i _ => a ▸ out i)
    simp only [Finset.card_univ,Slot,Fintype.card_fin,pow_zero,one_mul] at t
    omega
  obtain ⟨v,g,j⟩ := prune b ι sol d legal
  have lo := strict b b.base v (rest ι) (fun i m => (j i m).trans (ok i))
    (fun _ _ => rfl) (fun i _ h => out i ((g.trans a).symm.trans h))
  rw [(sizes ι).2,pow_zero,one_mul] at lo
  omega

theorem reserve_upper (sol : Fill.solvesAll q) (smaller : E<F)
    (paid : toll E F h≤r) (u : W) : across b ι q u r h := by
  let φ := (panel b ι).commonCNF.encode
  cases h with
  | zero =>
    obtain ⟨d,l,g,o⟩ := scan (h:=0) b φ q.answers Finset.univ u
      (r:=r) (by simpa only [Finset.card_univ,Slot,Fintype.card_fin,toll,ite_true] using paid)
    exact ⟨d,l,g,fun i => o _ (Finset.mem_univ _)⟩
  | succ h =>
    have low : 2^F-2^E≤r := paid
    have half : 2^E+2^E≤2^F := by
      rw [←Nat.mul_two,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) smaller
    obtain ⟨d,l,g,ok⟩ := scan (h:=h) b φ q.answers (seen ι) u
      (r:=r) (by rw [(sizes ι).1]; omega)
    obtain ⟨e,m,a,hit⟩ := scan (h:=h) b φ q.answers (rest ι) u
      (r:=r) (by rw [(sizes ι).2]; exact low)
    obtain ⟨v,center,others⟩ := separation b ι sol
    let f := fun z => q.answers φ (z++v)
    let next := fun x : Bool => if x then e else d
    refine ⟨.ask f next,⟨⟨v,fun _ => rfl⟩,?_⟩,?_,fun i => ?_⟩
    · intro w
      cases w
      · exact l
      exact m
    · change (next (f b.base)).call b.base=u
      have c : f b.base=true := center
      rw [c]
      exact a
    change (next (f (b.codes i).encode)).call (b.codes i).encode=b.row i
    by_cases s : i∈rest ι
    · have p : f (b.codes i).encode=true := (others i).mpr s
      rw [p]
      exact hit _ s
    have p : f (b.codes i).encode=false := Bool.eq_false_iff.mpr (mt (others i).mp s)
    rw [p]
    exact ok i (Classical.byContradiction fun k => s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,k⟩))

theorem exact_reserve (sol : Fill.solvesAll q) (smaller : E<F) (out : ∀ i, u≠b.row i) :
    across b ι q u r h ↔ toll E F h≤r :=
  ⟨reserve_lower b ι sol out,fun p => reserve_upper b ι sol smaller p _⟩

theorem actual_reserve {R : W → W} (sol : Fill.solvesAll q) (smaller : E<F)
    (pass : clear b) (invalid : ¬full b b.base) (audit : Crossing.contest R) :
    across b ι q (defend R b.page b.base) r h ↔ toll E F h≤r := by
  apply exact_reserve b ι sol smaller
  intro i same
  have g := (audit _ b.valid _).mp (fun hit => invalid ⟨b.valid,base_price b,hit⟩)
  exact g.2 (same.symm ▸ pass i : demand b.page b.base (defend R b.page b.base))

end
end KnotRoundTrip.Next.Saturation
