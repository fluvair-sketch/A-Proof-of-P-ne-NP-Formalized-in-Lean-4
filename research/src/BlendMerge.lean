import BlendPrice
import BlendWitness

/-! The four equal-length programs on one original packet are
the pointwise meet, the two single orientations, and the pointwise
join. A failure of the join is exactly a simultaneous solution. -/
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

variable {a₀ : Bool} {P Q : RawCircuit}

def unionAt (n : ℕ) (L R J : RawCircuit) :=
  ∀ t (m : Meta (desc n).toTM.Q) a v, Pivot.bit (pack n) J t m a v=
    (Pivot.bit (pack n) L t m a v || Pivot.bit (pack n) R t m a v)
def meetAt (n : ℕ) (L R J : RawCircuit) :=
  ∀ t (m : Meta (desc n).toTM.Q) a v, Pivot.bit (pack n) J t m a v=
    (Pivot.bit (pack n) L t m a v && Pivot.bit (pack n) R t m a v)

theorem merge (a : Pick.bounded f n n) (b : Pick.bounded g n n) :
    let D := circuit f g n
    unionAt n (D true false) (D false true) (D true true) ∧
      meetAt n (D true false) (D false true) (D false false) := by
  have u (l h) := (printing a b l h).2.2
  constructor <;> intro t m x v <;> apply Bool.eq_iff_iff.mpr
  · rw [Bool.or_eq_true,u true true,u true false,u false true]
    unfold permits policy
    cases lane (x 0) <;> simp <;> exact fun h => Or.inl h
  rw [Bool.and_eq_true,u false false,u true false,u false true]
  unfold permits policy
  cases lane (x 0) <;> simp <;> exact fun h => Or.inl h

def joint (f g : ℕ → Pick.Block) (n : ℕ) :=
  ∃ t<deadline (desc n), satisfies f n (reading (arity n) t) ∧
    satisfies g n (reading (arity n) t)

theorem individual (a : Pick.bounded f n n) (b : Pick.bounded g n n)
    (u : (l && h)=false) : Pick.honest n (circuit f g n l h).encode := by
  apply (good (printing a b _ _).2.2).mpr
  rintro t _ ⟨⟨y,_⟩,⟨x,_⟩⟩
  change l=true at y
  change h=true at x
  rw [x,y] at u;contradiction

theorem joined (a : Pick.bounded f n n) (b : Pick.bounded g n n) :
    ¬Pick.honest n (circuit f g n true true).encode ↔ joint f g n := by
  rw [good (printing a b _ _).2.2]
  simp only [policy,ite_true,Bool.false_eq_true,ite_false,true_and,joint]
  push Not
  rfl

theorem rows (a : Pick.bounded f n n) (b : Pick.bounded g n n) (r : Bits) :
    rawTest (Pick.page n) (circuit f g n true true).encode r≠[true] ↔
      ∃ t, gate n r t ∧ satisfies f n (reading (arity n) t) ∧
        satisfies g n (reading (arity n) t) := by
  rw [iff_both (printing a b _ _).2.2]
  simp [policy]

theorem fail_two (a : Pick.bounded f n n) (b : Pick.bounded g n n)
    (e : t<deadline (desc n)) (p : satisfies f n (reading (arity n) t))
    (q : satisfies g n (reading (arity n) t)) :
    ∃ V : Bool → Bits, Function.Injective V ∧ ∀ i, echo n t i (V i) ∧
      rawTest (Pick.page n) (circuit f g n true true).encode (V i)≠[true] := by
  obtain ⟨V,k,u⟩ := two_rows n e
  exact ⟨V,k,fun i => ⟨(u i).1,(rows a b _).mpr ⟨t,(u i).2,p,q⟩⟩⟩

end
end KnotRoundTrip.Next.Shore.Blend
