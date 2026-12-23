import OwnRanges

/-! A bounded trajectory is printed as a shared native circuit.
Absolute indices still have the original width w. The auxiliary
bound b is used to count decoders and never to change a row. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Quant.Early
open scoped Classical
noncomputable section

variable {D : TMDesc} {P : Packet} {w H b : ℕ} {C : RawCircuit}
    {U : Finset Writable} {E : List Span} {ctrl : ℕ → Meta D.toTM.Q}
    {data : ℕ → Writable → Γ}

theorem write (fit : D.w<b) (s : Small b H U ctrl) (cal : Calendar H U data E)
    (q : Ranges D w (2^b-1) C) :
    Calc (panel D w) C (57*H+21)
      (fun x => Matches H U ctrl data x.t x.m x.a x.v) := by
  have state : 2^D.w≤2^b-1 :=
    Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) fit)
  have cap := Nat.le_sub_one_of_lt s.fits
  have heads (j : ℕ) (h : j∈List.range (H+1)) :
      Calc (panel D w) C 4 (fun x => x.t=j → x.m=ctrl j) := by
    have le := Nat.le_of_lt_succ (List.mem_range.mp h)
    exact (q.times _ (le.trans cap)).calc.imp (header q state _ (s.heads _ le))
  have times := Bus.all (P:=fun j (x : Reading D w) => x.t=j → x.m=ctrl j)
    (List.range (H+1)) heads
  have spans (e : Span) (m : e∈E) : Calc (panel D w) C 12 (respects e) := by
    obtain ⟨a,h,u,_⟩ := cal.sound _ m
    apply duration q e a (h.trans cap)
    have l := s.loc e.cell u
    cases h : e.cell <;> rw [h] at l <;> exact l
  have cells := Bus.all (P:=fun e => respects (D:=D) (w:=w) e) E spans
  apply (times.and cells).adjust
  · rw [List.length_range]
    have len := cal.size
    have card := s.card
    omega
  intro x
  constructor
  · rintro ⟨p,k⟩ t
    refine ⟨p x.t (List.mem_range.mpr (Nat.lt_succ_of_le t)) rfl,fun i a => ?_⟩
    obtain ⟨e,m,y,l,u⟩ := cal.cover x.t t _ a
    have hit := k e m ⟨l,u⟩ i y.symm
    have letter := (cal.sound e m).2.2.2 x.t l u
    rw [y] at letter
    exact hit.trans letter.symm
  intro g
  constructor
  · intro j l e
    subst j
    exact (g (Nat.le_of_lt_succ (List.mem_range.mp l))).1
  intro e l active i loc
  obtain ⟨_,h,m,sound⟩ := cal.sound e l
  have a := (g (active.2.trans h)).2 i (by rw [loc];exact m)
  rw [loc] at a
  exact a.trans (sound x.t active.1 active.2)

def gates (w b H : ℕ) := 15*(2^b-1)+14*w+57*H+44

theorem reader (fit : D.w<b) (legal : D.w<w) (s : Small b H U ctrl)
    (cal : Calendar H U data E) :
    ∃ A : RawCircuit, A.WellFormed (width w) ∧ A.length≤gates w b H ∧
      ∀ t m a v, NativeFits w t m a →
        (invariantOfCode (k:=2) D w A t m a v=true ↔ Matches H U ctrl data t m a v) := by
  obtain ⟨C,q,p⟩ := ranges legal (2^b-1)
  obtain ⟨G,h,r⟩ := (write fit s cal q).make q.well
  obtain ⟨A,u,k,f⟩ := output h.top r
  refine ⟨A,u,?_,fun t m a v valid => ?_⟩
  · unfold gates
    have := h.fee
    omega
  have eq := f ⟨t,m,a,v,valid⟩
  change (A.eval? (query D w t m a v)).getD false=true ↔ _
  change A.eval? (query D w t m a v)=_ at eq
  rw [eq]
  exact decide_eq_true_iff

theorem widen {Q : Type} {f : ℕ → Meta Q} (h : Small b H U f) (l : b≤w) :
    Small w H U f := by
  have wider := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) l
  refine ⟨h.fits.trans_le wider,h.card,?_,?_⟩
  · intro j t
    obtain ⟨i,a,o⟩ := h.heads j t
    exact ⟨by omega,by omega,by omega⟩
  intro u t
  have g := h.loc u t
  cases u <;> simp only [addressAtMost] at g ⊢ <;> omega

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.write
#print axioms CoastlineQ.Own.Bus.reader
