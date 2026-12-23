import CoastBoundary
import CoastHinge

/-! Interface to the outer P verifier. Only one direction of row
agreement for a well-formed serialized circuit is needed. This
condition is explicit because the old packed-machine outer compiler
is not among this project's imported dependencies. -/
namespace KnotRoundTrip.Next.Coast
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open CoastlineQ (Pass Target Original)
open scoped Classical
noncomputable section
variable {k n m : ℕ} {p c r x y z : W} {dom body bad : Language} {q : Polynomial ℕ} {width : W → ℕ}
open Overall (compress)
open Overall.Fold (anchor)
open Overall.Fold.Leaf (exhibit actual decision)
variable (h : Contract dom body width q)
variable {f : W → W}

open CircuitCode
def judge (body : Language) (p c r : W) := pair (pair p c) r∈body
def uniformRow (dom body : Language) (width : W → ℕ) (R : W → W) :=
  ∀ p∈dom, ∀ c, ¬Good body width p c ↔ Miss body width p c (R (pair p c))
def screen (dom body : Language) (width : W → ℕ) (p : W) (S : Finset W) :=
  p∈dom ∧ ∃ c : W, c.length≤p.length^3 ∧ ∀ r∈S, r.length=width p → judge body p c r
def short (p : W) (c : W) := c.length≤p.length^3

structure Linked (dom body : Language) (width : W → ℕ) (p : W) where
  raw : TMDesc
  w : ℕ
  d : ℕ
  config : Cfg 1 raw.toTM.Q
  state : ℕ → Option raw.toTM.Q
  valid : p∈dom
  bound : 1024≤p.length
  negative : Native.Negative raw w d config
  wires : w=2*p.length+3
  field : width p=Native.trialBitLength 2 w
  translate : ∀ C, Native.within w p.length C → ∀ r, r.length=width p →
     Native.clears raw w d config state C r → judge body p C.encode r

variable {R : W → W}

theorem finite (L : Linked dom body width p) (S : Finset W) (l : S.card≤Native.limit p.length) :
    screen dom body width p S := by
  obtain ⟨C,w,h,a⟩ := Native.small L.negative L.state L.bound L.wires S l
  exact ⟨L.valid,C.encode,h,fun r m k => L.translate C ⟨w,h⟩ r k (a _ m)⟩

theorem pivot (L : Linked dom body width p) (e : ¬Original dom width body p)
    (j : uniformRow dom body width R) (c : W) (b : short p c) :
    Miss body width p c (R (pair p c)) :=
  (j p L.valid c).mp fun t => e ⟨L.valid,c,b,t⟩

theorem avoids (L : Linked dom body width p) (e : ¬Original dom width body p)
    (j : uniformRow dom body width R) (S : Finset W) (l : S.card≤Native.limit p.length) :
    ∃ C, Native.within L.w p.length C ∧
      (∀ r∈S, Native.clears L.raw L.w L.d L.config L.state C r) ∧
      Miss body width p C.encode (R (pair p C.encode)) ∧ R (pair p C.encode)∉S := by
  obtain ⟨C,w,h,a⟩ := Native.small L.negative L.state L.bound L.wires S l
  have t := pivot L e j _ h
  exact ⟨C,⟨w,h⟩,a,t,fun m => t.2 (L.translate C ⟨w,h⟩ _ t.1 (a _ m))⟩

theorem sphere (L : Linked dom body width p) (e : ¬Original dom width body p) :
    ∃ S, Native.Boundary L.raw L.w L.d p.length L.config L.state S ∧
      ∃ F : ↥S → RawCircuit, Function.Injective F ∧
      ∀ r, Native.within L.w p.length (F r) ∧
      ∀ t∈S, Native.clears L.raw L.w L.d L.config L.state (F r) t ↔ t≠r.val := by
  have v : ¬Native.simultaneous L.raw L.w L.d p.length L.config L.state := by
    rintro ⟨C,w,q⟩
    apply e
    refine ⟨L.valid,C.encode,w.2,fun r h => L.translate C w r h (q r ?_)⟩
    exact (Native.words_iff _ _).mpr (h.trans L.field)
  obtain ⟨S,h⟩ := Native.minimal L.negative L.bound L.wires v
  exact ⟨S,h,Native.facets h⟩

theorem hit (L : Linked dom body width p) (j : uniformRow dom body width R)
    (S : Finset W) (l : S.card≤Native.limit p.length)
    (range : ∀ C, Native.within L.w p.length C → R (pair p C.encode)∈S) :
    ∃ C, Native.within L.w p.length C ∧ Good body width p C.encode := by
  obtain ⟨C,w,h,a⟩ := Native.small L.negative L.state L.bound L.wires S l
  have p0 : Native.within L.w p.length C := ⟨w,h⟩
  refine ⟨C,p0,?_⟩
  by_contra n
  have t := (j p L.valid _).mp n
  exact t.2 (L.translate C p0 _ t.1 (a _ (range C p0)))

include h
theorem reinforcement (M : TM k) (m : Elevator.Third.Window.monitor M) :
    ∃ R∈FP, uniformRow dom body width R ∧
    ∀ p, ∀ L : Linked dom body width p, ∀ S : Finset W,
    S.card≤Native.limit p.length →
      ((∃ C, Native.within L.w p.length C ∧ Good body width p C.encode) ∨
       ∃ C, Native.within L.w p.length C ∧
         (∀ r∈S, Native.clears L.raw L.w L.d L.config L.state C r) ∧
         Miss body width p C.encode (R (pair p C.encode)) ∧ R (pair p C.encode)∉S) := by
  obtain ⟨R,f,j⟩ := (monitor h M m).2
  refine ⟨R,f,j,fun p L S l => ?_⟩
  obtain ⟨C,w,r,q⟩ := Native.small L.negative L.state L.bound L.wires S l
  have b : Native.within L.w p.length C := ⟨w,r⟩
  by_cases t : Good body width p C.encode
  · exact .inl ⟨C,b,t⟩
  have z := (j p L.valid _).mp t
  exact .inr ⟨C,b,q,z,fun a => z.2 (L.translate _ b _ z.1 (q _ a))⟩
end
end KnotRoundTrip.Next.Coast
