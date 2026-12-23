import LFinal

/-! Same positive input, original gate (no enforced fallback), actual
physical time, three-component link, and five-component link. -/
namespace KnotRoundTrip.Next.JointLink
open Complexity BarrierRoundTrip
open Thread (Built Public)
open Plain (price sound discarded)
open Register (Gate)
open Stars (W)
open Fan (Row Plan input label substantial old)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate} {t : ℕ}

def large (g : W → W) (D : Gate) (v : Row t) (p : Plan t) :=
  let x := input v p
  substantial g D v p ∧
    2+4*2^t≤span x (g x) (D x) 0 ∧
    (16:ℤ)*4^t ≤ linked Y x (g x) (D x) ∧
    ∀ r, travel x0 y0 r x (g x) (D x)≠1

theorem principal (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (D x))
    {v : Row t} {p : Plan t} (e : substantial g D v p) : large g D v p := by
  let x := input v p
  have h : 1+2*2^t≤price x (g x) (D x) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ e.1) _).trans e.2.2.1
  have eq := (three (b x) (s x) 0).2.1
  have k := (connection (b x) (s x) Y).1
  change linked Y x (g x) (D x) = (((price x (g x) (D x):ℤ)-1)*(-2))^2 at k
  refine ⟨e,by change 2+4*2^t≤span x (g x) (D x) 0;omega,?_,?_⟩
  · change (16:ℤ)*4^t≤linked Y x (g x) (D x)
    have u : 2*(2:ℤ)^t≤(price x (g x) (D x):ℤ)-1 := by
      have hh : 2*((2^t:ℕ):ℤ)≤(price x (g x) (D x):ℤ)-1 := by omega
      simpa using hh
    have pos : 0≤2*(2:ℤ)^t := by positivity
    rw [k,show (4:ℤ)=(2:ℤ)^2 by decide,pow_right_comm]
    nlinarith [pow_le_pow_left₀ pos u 2]
  intro r
  exact (three (b x) (s x) r).1.mpr (by have := Nat.two_pow_pos t;omega)

theorem timed (P : PNP.ClockBridge.OneHead) (pos : 0<t) (d : ℕ)
    (room : Tape.records P t d*(4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t), Thread.best (input v p) (label v) ∧
    SAT.ThreeSAT.Witness (input v p) [] ∧
    ∀ g : W → W, (∀ x, Built x (g x)) →
    ∀ D : Gate, Tape.realizes P D → (∀ x, sound x (g x) (D x)) →
    (∃ r, Tape.accepts P (P.start (pair (input v p) (label v))) r) ∧
    (large g D v p ∨ Tape.expensive P v p d) := by
  obtain ⟨v,p,h,w,_,j⟩ := Tape.physical P pos d room
  refine ⟨v,p,h,w,fun g b D a s => ?_⟩
  obtain ⟨ok,l⟩ := j g b D a s
  exact ⟨ok,l.imp_left (principal b s)⟩

theorem compare (b : ∀ x, Built x (g x)) (v : Row t) (p : Plan t) :
    let x := input v p
    price x (g x) (Fan.scan x)=1 ∧ span x (g x) (Fan.scan x) 0=2 ∧
    (∀ w, linked w x (g x) (Fan.scan x)=0) ∧
    (∀ i, TwistWord.gain x (g x) Fan.scan i=0) := by
  let x := input v p
  obtain ⟨m,k⟩ := Fan.contrast (Fan.make v p) (b x)
  have s := Fan.scan_safe (b x)
  refine ⟨m,?_,fun w => (connection (b x) s w).2.1.mpr (.inl m),fun i => (k i).1⟩
  rw [(three (b x) s 0).2.1,m]

end
end KnotRoundTrip.Next.JointLink
