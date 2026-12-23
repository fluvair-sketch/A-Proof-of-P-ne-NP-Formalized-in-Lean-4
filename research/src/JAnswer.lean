import JMeridian
import BFinal

/-! A single algebraic conclusion covering every flag pattern.
The standard braid and trace realization of the hypotheses is
given in the paper; they are stated explicitly here. -/
namespace KnotRoundTrip.Next.Jones
open Five
open Brunnian
variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]

structure Model (R A : Type) [CommRing R] [Ring A] [Algebra R A] where
  u : R
  v : R
  uv : u*v=1
  p : Point R A Op
  parameter : p.t=u-1
  cap : ℕ → A
  loop : ∀ i, cap i*cap i=(-(u+v)) • cap i
  generator0 : p.at0 (cap 0)=p0-1
  generator1 : p.at0 (cap 1)=p1-1
  generator2 : p.at0 (cap 2)=p2-1
  generator3 : p.at0 (cap 3)=p3-1
  trace : Trace R A
  spec : R → ℤ
  compatible : ∀ a, spec (trace.f a)= -tr (p.at0 a)

namespace Model
variable (m : Model R A)
def mer (i : ℕ) := meridian m.u m.v m.uv (m.cap i) (m.loop i)

theorem lead1 {i : ℕ} {c : Op} (e : m.p.at0 (m.cap i)=c-1) :
    lead m.p 1 (m.mer i) (base c) := by
  have a := tangent m.uv (m.cap i) (m.loop i) m.p m.parameter
  rwa [e,show 1+2*(c-1)=base c by unfold base;noncomm_ring] at a

def paths (b : Flags) := Universal.value m.mer (emit b four 0)
def gain (b : Flags) := m.trace.f (m.paths b:A)-m.trace.f 1

theorem open_word (b : Flags) (h : lit b four 0) :
    m.paths b=word (m.mer 0) (word (m.mer 1) (word (m.mer 2) (m.mer 3))) := by
  obtain ⟨a,e,f,g⟩ := (simultaneous _).mp h
  simp only [paths,four,Brunnian.right,emit,size,Universal.action,Nat.zero_add,
    show (1+1:ℕ)=2 by rfl,show (2+1:ℕ)=3 by rfl,a,e,f,g,ite_true]
  simp [word,Universal.value,Universal.factor]

theorem zero (b : Flags) (off : ¬lit b four 0) : m.paths b=1 ∧ m.gain b=0 := by
  have e : m.paths b=1 := by
    rw [paths,←Brunnian.map,blank _ _ _ off,map_one]
  exact ⟨e,by simp [gain,e]⟩

theorem coefficient (b : Flags) :
    ∃ u : R, 2*m.gain b=m.p.t^8*u ∧
      m.spec u=magnus 4 (emit b four 0)*unit8*(2*(-2)*2^8) := by
  by_cases h : lit b four 0
  · have t := Five.coefficient8 m.trace m.p m.spec m.compatible
      (m.mer 0) (m.mer 1) (m.mer 2) (m.mer 3)
      (polynomial m.uv _ (m.loop 0))
      (m.lead1 m.generator0) (m.lead1 m.generator1) (m.lead1 m.generator2) (m.lead1 m.generator3)
    obtain ⟨u,e,_,s⟩ := t
    refine ⟨u,by rw [gain,open_word m _ h];exact e,?_⟩
    have hit : magnus 4 (emit b four 0)=1 := (Brunnian.exact b four).1.mp h
    rw [hit,one_mul,calibrated,s]
  · have no : magnus 4 (emit b four 0)=0 :=
      Brunnian.zero _ (by decide) _ (blank _ _ _ h)
    have q : m.trace.f 0=0 := by
      have eq := m.trace.sub (0:A) 0
      rwa [sub_self,sub_self] at eq
    have tag : m.spec 0=0 := by
      have t := m.compatible 0
      rw [q,map_zero] at t
      simpa [tr,both,diagonal] using t
    exact ⟨0,by rw [(zero m _ h).2,mul_zero,mul_zero],by rw [tag,no,zero_mul,zero_mul]⟩

end Model
end KnotRoundTrip.Next.Jones
