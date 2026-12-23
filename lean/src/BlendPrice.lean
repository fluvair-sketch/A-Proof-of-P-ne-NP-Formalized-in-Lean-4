import BlendFields
import DuoCost

/-! All four switch settings have precisely the same serialized
cost. The original cubic budget is never scaled up. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open Pick (checkList clockBit reading satisfies bit stream)
variable {f g : ℕ → Pick.Block} {a d : BoolFormula} {l h : Bool}

def arm (f : ℕ → Pick.Block) (n : ℕ) (b : Bool) := conj (bit b) (checkList f n)
def flag (f g : ℕ → Pick.Block) (n : ℕ) (l h : Bool) :=
  guards (arity n) (arm f n l) (arm g n h)
def circuit (f g : ℕ → Pick.Block) (n : ℕ) (l h : Bool) :=
  (flag f g n l h).compileRaw (Coast.Native.width (arity n))
def policy (f g : ℕ → Pick.Block) (n : ℕ) (l h b : Bool) (t : ℕ) :=
  (if b then h else l)=true ∧ satisfies (if b then g else f) n (reading (arity n) t)

theorem size (f g : ℕ → Pick.Block) (n : ℕ) (l h : Bool) :
    (flag f g n l h).size=54*n+23 := by
  simp only [flag,guards,split,arm,BoolFormula.size,Pick.bit_size,Pick.length]
  omega

theorem legal (q : Pick.bounded f n n) (l : Bool) :
    ∀ i∈(arm f n l).vars, i<arity n := by
  have t := Pick.fits_time q (Pick.room n)
  have b : (bit l).vars=∅ := by cases l <;> rfl
  simpa only [arm,BoolFormula.vars,b,Finset.empty_union] using t

theorem priced {N n : ℕ} (j : 1024+28*n≤N) :
    price (14*N+27) (54*n+23)≤N^3 := by
  obtain ⟨_,u⟩ := Coast.Native.fee (N:=N) (by omega)
  refine le_trans (Coast.Table.mono ?_) u
  have s : 32≤Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have b := Nat.mul_le_mul_left N s
  unfold limit;omega

theorem printing (q : Pick.bounded f n n) (v : Pick.bounded g n n) (l h : Bool) :
    (circuit f g n l h).WellFormed (Coast.Native.width (arity n)) ∧
    Pick.fit n (circuit f g n l h).encode ∧ models n (policy f g n l h) (circuit f g n l h) := by
  let W := Coast.Native.width (arity n)
  have p := legal q l
  have y := legal v h
  have z : ∀ i∈(flag f g n l h).vars, i<W := by
    intro i t
    simp only [flag,guards,split,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at t
    unfold W Coast.Native.width
    rcases t with a|b|((c|d)|u)|((c|d)|u)
    all_goals first | have := p i u;omega | have := y i u;omega | omega
  obtain ⟨ok,k,e⟩ := Raw.render W (flag f g n l h) (by unfold W Coast.Native.width;omega) z
  refine ⟨ok,?_,fun t m a u => ?_⟩
  · have l₀ := RawCircuit.encode_length_le W _ _ k ok.2
    have b : price W (flag f g n l h).size≤(Pick.page n).length^3 := by
      rw [size]
      unfold W
      rw [arity,(Coast.Native.sizes _).2.2.2.1]
      exact priced (Pick.budget_floor n)
    exact l₀.trans b
  let x := query (desc n) (arity n) t m a u
  change CoastlineQ.Quant.Binary.observe ((flag f g n l h).compileRaw W) x=true ↔ _
  have w : 2≤arity n := by have := Pick.room n;omega
  refine (iff_of_eq (congrArg (·=true) (e x (fixed m a u)))).trans ?_
  apply (reading_ok m a u w p y).trans
  unfold permits policy
  cases s : lane (a 0) <;>
    simp only [arm,BoolFormula.eval,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true,
      Pick.recognizes] <;> cases l <;> cases h <;> simp [bit,BoolFormula.eval]

theorem same_cost (f g : ℕ → Pick.Block) (n : ℕ) (l h p q : Bool) :
    (circuit f g n l h).encode.length=(circuit f g n p q).encode.length := by
  have a (u : ℕ → Pick.Block) (x y : Bool) : Duo.EqualFee (arm u n x) (arm u n y) :=
    Duo.fee_and (Duo.fee_bit _ _) (Duo.self _)
  have v : Duo.EqualFee (flag f g n l h) (flag f g n p q) :=
    Duo.fee_and (Duo.self _) (Duo.fee_or (Duo.self _)
      (Duo.fee_or (Duo.fee_and (Duo.self _) (a _ _ _)) (Duo.fee_and (Duo.self _) (a _ _ _))))
  simp only [circuit,RawCircuit.encode,List.length_append,BoolFormula.length_compileRaw,v.1]
  exact congrArg (_+·) (v.2 _)

end
end KnotRoundTrip.Next.Shore.Blend
