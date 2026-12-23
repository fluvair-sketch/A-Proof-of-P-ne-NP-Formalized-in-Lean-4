import Complexitylib.Circuits.Encoding.Formula
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-! Arbitrary labels on a finite list of fixed-width queries.
A binary decision tree need not compare all w bits at every
leaf. It needs at most s-1 nonconstant splits on s points. -/
namespace KnotRoundTrip.Next.Coast.Table
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section
abbrev Bits := List Bool
variable {N K w j m : ℕ} {x y : Bits} {S : Finset Bits}
def atBit (x : Bits) (j : ℕ) := x[j]?.getD false

open BoolFormula (var tru fls conj disj neg)
def fits (w : ℕ) (S : Finset Bits) (f : Bits → Bool) (a : BoolFormula) :=
    (∀ j∈a.vars, j<w) ∧ (∀ x∈S, a.eval (atBit x)=f x)

theorem split_bit (a : x.length=w) (b : y.length=w) (h : x≠y) :
    ∃ j<w, atBit x j≠atBit y j := by
  by_contra! n
  apply h
  refine List.ext_getElem (a.trans b.symm) ?_
  intro i l u
  have t := n i (l.trans_eq a)
  simpa [atBit,l,u] using t

def branch (i : ℕ) (p q : BoolFormula) := disj (conj (var i) p) (conj (neg (var i)) q)
theorem cost (i : ℕ) (p q : BoolFormula) : (branch i p q).size=p.size+q.size+6 := by
  simp only [branch,BoolFormula.size];omega
theorem eval (i : ℕ) (p q : BoolFormula) (a : ℕ → Bool) :
    (branch i p q).eval a=(if a i then p.eval a else q.eval a) := by
  cases h : a i <;> simp [branch,BoolFormula.eval,h]
theorem stitch {f : Bits → Bool} (h : j<w) {p q : BoolFormula}
    (a : fits w (S.filter fun x => atBit x j=true) f p)
    (b : fits w (S.filter fun x => ¬atBit x j=true) f q) :
    fits w S f (branch j p q) := by
  constructor
  · intro i l
    simp only [branch,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at l
    rcases l with (rfl|s)|(rfl|s)
    · exact h
    · exact a.1 _ s
    · exact h
    exact b.1 _ s
  intro x l;rw [eval];split
  · exact a.2 _ (Finset.mem_filter.mpr ⟨l,by assumption⟩)
  exact b.2 _ (Finset.mem_filter.mpr ⟨l,by assumption⟩)

theorem tree (f : Bits → Bool) (h : ∀ x∈S, x.length=w) (v : S.Nonempty)
    (s : S.card≤K) : ∃ p, fits w S f p ∧ p.size+6≤7*S.card := by
  induction K generalizing S with
  | zero => have := Finset.card_pos.mpr v;omega
  | succ K ih =>
    obtain ⟨x,t⟩ := v
    by_cases e : ∀ y∈S, f y=f x
    · have l := Finset.card_pos.mpr (show S.Nonempty from ⟨_,t⟩)
      cases k : f x
      · refine ⟨fls,⟨by simp [BoolFormula.vars],fun y a => ?_⟩,by simp [BoolFormula.size];omega⟩
        exact k.symm.trans (e _ a).symm
      refine ⟨tru,⟨by simp [BoolFormula.vars],fun y a => ?_⟩,by simp [BoolFormula.size];omega⟩
      exact k.symm.trans (e _ a).symm
    push Not at e
    obtain ⟨y,r,n⟩ := e
    obtain ⟨i,b,u⟩ := split_bit (h x t) (h y r) (fun q => n (congrArg f q.symm))
    let U := S.filter (fun a => atBit a i=true)
    let V := S.filter (fun a => ¬atBit a i=true)
    have st : U.Nonempty ∧ V.Nonempty := by
      cases a : atBit x i <;> cases c : atBit y i <;> simp [a,c] at u
      · exact ⟨⟨y,Finset.mem_filter.mpr ⟨r,c⟩⟩,⟨x,Finset.mem_filter.mpr ⟨t,by simp [a]⟩⟩⟩
      exact ⟨⟨x,Finset.mem_filter.mpr ⟨t,a⟩⟩,⟨y,Finset.mem_filter.mpr ⟨r,by simp [c]⟩⟩⟩
    have total : U.card+V.card=S.card := Finset.card_filter_add_card_filter_not _
    have s1 := Finset.card_pos.mpr st.1
    have s2 := Finset.card_pos.mpr st.2
    obtain ⟨p,c1,k1⟩ := ih (S:=U) (fun _ a => h _ (Finset.mem_filter.mp a).1) st.1 (by omega)
    obtain ⟨q,c2,k2⟩ := ih (S:=V) (fun _ a => h _ (Finset.mem_filter.mp a).1) st.2 (by omega)
    exact ⟨_,stitch b c1 c2,by rw [cost];omega⟩
end
end KnotRoundTrip.Next.Coast.Table
