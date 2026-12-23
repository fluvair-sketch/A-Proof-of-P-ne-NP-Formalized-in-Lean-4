import HRead

/-! If the frame is commuting, this word reads each frame entry.
On an actual embedded six-vertex path it always reads entry zero.
These five tests eliminate spurious backgrounds before the switch. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Frame (joins Ref)
open Switch (reference Code)
open KnotRoundTrip.Next.Universal.Small (Tuple data)
noncomputable section

def step (i j : Fin 5) : Code :=
  [(i,true),(j,true),(i,true),(j,true),(i,true),(j,true)]
def p0 : Code := [(0,true)]
def p1 := p0 ++ step 0 1
def p2 := p1 ++ step 1 2
def p3 := p2 ++ step 2 3
def p4 := p3 ++ step 3 4
def track : Fin 5 → Code
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4

set_option maxRecDepth 32768 in
theorem level (i : Fin 5) : value ref (track i)=ref 0 := by
  have ok : ∀ i j, value ref (track i) j=ref 0 j := by decide +kernel
  exact Equiv.ext (ok _)

variable {I : Type} {u : Tuple I}
theorem go (h : Frame.quiet (reference u)) {w : Code} {i : Fin 5}
    (e : value (reference u) w=reference u i) (j : Fin 5) :
    value (reference u) (w++step i j)=reference u j := by
  let a := reference u i
  let b := reference u j
  have aa : a*a=1 := Small.square (u (.inl i))
  have bb : b*b=1 := Small.square (u (.inl j))
  have t : value (reference u) (step i j)=(a*b)^3 := by
    simp [step,value,factor,pow_succ,a,b,mul_assoc]
  have q : (a*b)^2=1 := by
    rw [pow_two,mul_assoc,←mul_assoc b a b,show b*a=a*b from h _ _,mul_assoc a b b,bb,mul_one,aa]
  rw [join,e,t,show 3=2+1 from rfl,pow_succ,q,one_mul]
  change a*(a*b)=b
  rw [← mul_assoc,aa,one_mul]

theorem offTrack (h : Frame.quiet (reference u)) (j : Fin 5) :
    value (reference u) (track j)=reference u j := by
  have h0 : value (reference u) p0=reference u 0 := by simp [value,p0,factor]
  have h1 := go h h0 1
  have h2 := go h h1 2
  have h3 := go h h2 3
  have h4 := go h h3 4
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

def guide (u : Tuple I) : Name I → S
  | .inl j => value (reference u) (track j)
  | .inr i => data u (.inr i)

theorem standard {p : S} (g : ∀ i, reference u i=conj p (ref i)) (j : Fin 5) :
    guide u (.inl j)=conj p (ref 0) := by
  rw [guide,Switch.rename _ g,level]

theorem inactive (q : Frame.quiet (reference u)) (j : Name I) : guide u j=data u j := by
  cases j with
  | inl j => exact offTrack q j
  | inr i => rfl

def reserved (n : ℕ) (f : ℕ → I) (i : I) := ∃ k<2^n, f k=i
def before (n : ℕ) (f : ℕ → I) (u : Tuple I) :=
  Switch.pass (reference u) ∧ ∀ i : I,
    (reserved n f i → ∀ j, joins (data u (.inr i)*reference u 0) (data u j)) ∧
    (¬reserved n f i → ∀ j, joins (data u (.inr i)) (guide u j))

theorem quiet {n : ℕ} {f : ℕ → I} (e : before n f u) (q : Frame.quiet (reference u)) :
    Small.Quiet u := by
  have right (i : I) (j : Fin 5) : joins (data u (.inr i)) (reference u j) := by
    by_cases a : reserved n f i
    · exact Frame.cancel ((e.2 i).1 a (.inl j)) (q 0 j)
    have z := (e.2 i).2 a (.inl j)
    rw [inactive q] at z
    exact z
  rintro (a|b) (c|d)
  · exact q _ _
  · exact Frame.symm (right _ _)
  · exact right _ _
  by_cases h : reserved n f b
  · exact Frame.cancel ((e.2 b).1 h (.inr d)) (Frame.symm (right d 0))
  exact (e.2 b).2 h (.inr d)

theorem pin {n : ℕ} {f : ℕ → I} (e : before n f u) {p : S}
    (g : ∀ i, reference u i=conj p (ref i)) {i : I} (v : reserved n f i) :
    data u (.inr i)=conj p (ref 0) := by
  apply Frame.pin p (data u (.inr i)) 0
  intro j
  rw [←g,←g]
  exact (e.2 _).1 v (.inl j)

end
end KnotRoundTrip.Next.Universal.Hide
