import SlimCase

/-! Lift the small logical clock and addresses to the unchanged
full-width observations. A distant alias cannot impersonate a
watched address. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

variable {U : Finset Writable} {ctrl : ℕ → Meta D.toTM.Q} {ink : ℕ → Writable → Γ}
  {m : Meta D.toTM.Q} {a : Addr} {t : ℕ} {v : Ink}

theorem grow (h : Small u H U ctrl) (l : u≤w) : Small w H U ctrl := by
  have p : 2^u≤2^w := Nat.pow_le_pow_right (by decide) l
  refine ⟨h.fits.trans_le p,h.card,fun j k => ?_,fun a e => ?_⟩
  · obtain ⟨x,y,z⟩ := h.heads j k
    exact ⟨by omega,by omega,by omega⟩
  have g := h.loc _ e
  cases a <;> simp only [addressAtMost] at g ⊢ <;> omega

theorem unchanged (h : Small u H U ctrl) :
    Matches H U ctrl ink t m (adjust u (modes u a) a) v ↔
      Matches H U ctrl ink t m a v := by
  unfold Matches
  apply forall_congr'
  intro _
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro f i p
    rcases project h.loc a i with ⟨e,_⟩|⟨_,q⟩
    · exact e ▸ f i (e.symm ▸ p)
    exact (q p).elim
  intro f i p
  rcases project h.loc a i with ⟨e,q⟩|⟨q,_⟩
  · rw [e];exact f i q
  exact (q p).elim

theorem readable (h : Small u H U ctrl) (l : u+1≤w)
    (test : Tests D (u+1) k (Matches H U ctrl ink)) (b : Fin 2 → Bool) :
    Under D w k (fun t m a v => valid u H D t m a v ∧ modes u a=b) (Matches H U ctrl ink) := by
  obtain ⟨G,z,n,f⟩ := test
  obtain ⟨F,p,g,q⟩ := replace (typed D l b) G z
  refine ⟨F,p,g.trans_le n,?_⟩
  rintro t m a v _ ⟨⟨early,r,s,d⟩,rfl⟩
  have e := q ⟨t,m,a,v⟩
  have small : NativeFits (u+1) t m (adjust u (modes u a) a) := by
    have := h.fits
    have pos := Nat.two_pow_pos u
    refine ⟨?_,?_,?_,?_,bound u a⟩ <;> rw [Nat.pow_succ] <;> omega
  exact (iff_of_eq (congrArg (·=true) e)).trans ((f _ _ _ v small).trans (unchanged h))

def count (w u H : ℕ) := 2048*(H+1)*(u+2)+64*(w+1)
def exactTest (D : TMDesc) (H : ℕ) (U : Finset Writable)
    (ctrl : ℕ → Meta D.toTM.Q) (ink : ℕ → Writable → Γ) : Check D :=
  fun t m a v => t≤H ∧ Matches H U ctrl ink t m a v

theorem guarded (l : u+1≤w) (b : D.w<u) (h : Small u H U ctrl)
    {E : List Span} (cal : Calendar H U ink E) :
    Tests D w (count w u H) (exactTest D H U ctrl ink) := by
  have low : Tests D (u+1) (512*(H+1)*(u+1+1)) (Matches H U ctrl ink) :=
    Early.render (by omega) (grow h (Nat.le_succ u)) cal
  have r := boxes (R:=valid u H D) (by omega : u≤w) (readable h l low)
  have v := (grow h (by omega : u≤w)).fits
  refine (close (tests D (by omega : u≤w) v) r).adjust ?_ ?_
  · unfold sum limit count
    simp only [Nat.add_assoc]
    nlinarith
  intro t m a v
  exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q =>
    ⟨⟨q.1,by rw [(q.2 q.1).1];exact h.heads _ q.1⟩,q.2⟩⟩

end
end KnotRoundTrip.Next.Shore.Slim
