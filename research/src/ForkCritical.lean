import ForkAll
import PivotMiddle

/-! On the very same physical header, every cubic prefix maximizer
sets both bits. Clearing the complete prefix needs more than the
old budget. No choice among the other three patterns is privileged
by the full unbounded checker. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

theorem focus {H : ℕ} (g : Pivot.Triple P F H r t m a v) :
    active P (mark t m v) ∧ ∀ C, Pivot.values P t m a v C →
      yes P F C (mark t m v) false ∧ yes P F C (mark t m v) true := by
  have q := (Early.oldFits (P:=P) g.decoded).2
  have l : head F (mark t m v)=m := by
    change (⟨F.hot,m.inputHead,m.workHead,1⟩ : Meta P.D.toTM.Q)=m
    rw [←g.who]
    exact (congrArg (fun u => (⟨m.state,m.inputHead,m.workHead,u⟩ : Meta P.D.toTM.Q))
      g.head.symm)
  refine ⟨⟨g.step.2.1.1,q.2.1,q.2.2.1⟩,fun C e => ?_⟩
  unfold yes address
  rw [l]
  exact Pivot.said e

def diagnosis (D : TM k) (pad : ℕ) (r : Bits) (U : Finset Bits) (i : Key) :=
  let X := pack D pad
  let F := rule D
  let p := page D pad
  active X i ∧ (∃ c, Pivot.contender p U (Pivot.order D pad) r c) ∧
    (∀ c, Pivot.contender p U (Pivot.order D pad) r c →
      ∃ C, c=RawCircuit.encode C ∧ yes X F C i false ∧ yes X F C i true) ∧
    (∀ C, complete X C → ¬(yes X F C i false ∧ yes X F C i true)) ∧
    (∀ x y : Bool, (x && y)=false →
      ∃ C : RawCircuit, complete X C ∧ p.length^3<C.encode.length ∧ C.encode.length≤cost X ∧
        (yes X F C i false ↔ x=true) ∧ (yes X F C i true ↔ y=true))

theorem transition (h : real D pad) {U : Finset Bits} {H : ℕ}
    (u : Pivot.full D pad H r c U) :
    ∃ i : Key, H < i.time ∧ diagnosis D pad r U i := by
  obtain ⟨t,m,a,v,g,read,_⟩ := u.2.2.2
  let i := mark t m v
  obtain ⟨e,l⟩ := focus g
  refine ⟨i,g.later,e,⟨c,u.2.1⟩,?_,?_,?_⟩
  · intro y q
    obtain ⟨C,f,_,t⟩ := read y q
    exact ⟨C,f,l C t⟩
  · rintro C q ⟨x,y⟩
    exact clash (P:=pack D pad) (negative h) (Cut.author D) (Verdict.codec h) q e x y
  intro x y z
  let R : Paint := fun _ b => (if b then y else x)=true
  have ok : available (pack D pad) R := by
    intro _ _ g₀ g₁
    change x=true at g₀
    change y=true at g₁
    rw [g₀,g₁] at z;contradiction
  obtain ⟨C,_,b,k,f,w⟩ := (original h R).mp ok
  exact ⟨C,(checked D pad C).mpr f,b,k,w i e false,w i e true⟩

end
end KnotRoundTrip.Next.Shore.Fork
