import ClauseCount
import Complexitylib.Encoding.Pairing

/-! A complete initial sequence of 3-clauses stays a sequence of
complete clauses in every well-formed continuation of the bit prefix.
The cut itself may be in the middle of any bit pair. -/
namespace Elevator.PrefixParse
open Complexity Complexity.SAT
abbrev Bits := List Bool

theorem peel {x y z w : Bits} (e : doubleBits x ++ z = pair y w) :
    ∃ r, y=x++r ∧ z=pair r w := by
  induction x generalizing y with
  | nil => exact ⟨y,rfl,e⟩
  | cons b x ih =>
    cases y with
    | nil =>
      change b::b::(doubleBits x++z)=false::true::w at e
      cases b <;> simp at e
    | cons c y =>
      rw [doubleBits_cons,List.cons_append,List.cons_append,pair_cons_eq,List.cons.injEq,
        List.cons.injEq] at e
      obtain ⟨rfl,_,t⟩ := e
      obtain ⟨r,rfl,h⟩ := ih t
      exact ⟨r,rfl,h⟩

theorem literal (l : Lit) (c : Clause) (z : Bits) :
    (Clause.encode (l::c))++z = pair l.encodeRaw (c.encode++z) := by
  simp only [Clause.encode_cons,doubleBits,pair,delimit,List.append_assoc]

theorem clause {c d : Clause} {z w : Bits} (len : c.length=d.length)
    (e : c.encode++z=d.encode++w) : c=d ∧ z=w := by
  induction c generalizing d with
  | nil =>
    have p : d=[] := List.length_eq_zero_iff.mp len.symm
    subst d
    exact ⟨rfl,e⟩
  | cons a c ih =>
    cases d with
    | nil => simp at len
    | cons b d =>
      rw [literal,literal] at e
      obtain ⟨x,y⟩ := pair_inj e
      have ab := Lit.encodeRaw_injective x
      obtain ⟨cd,u⟩ := ih (Nat.succ.inj len) y
      exact ⟨by rw [ab,cd],u⟩

theorem formula {φ ψ : CNF} {z : Bits} (legal : φ.Is3CNF) (full : ψ.Is3CNF)
    (e : φ.encode++z=ψ.encode) : ∃ τ : CNF, ψ=φ++τ ∧ z=τ.encode := by
  induction φ generalizing ψ with
  | nil => exact ⟨ψ,rfl,e⟩
  | cons c φ ih =>
    cases ψ with
    | nil =>
      have l := congrArg List.length e
      simp only [CNF.encode_cons,CNF.encode_nil,List.length_append,List.length_nil,List.length_cons] at l
      omega
    | cons d ψ =>
      obtain ⟨lc,lφ⟩ := CNF.is3CNF_cons.mp legal
      obtain ⟨ld,lψ⟩ := CNF.is3CNF_cons.mp full
      simp only [CNF.encode_cons,List.append_assoc] at e
      obtain ⟨rfl,t⟩ := clause (lc.trans ld.symm) e
      obtain ⟨τ,rfl,eq⟩ := ih lφ lψ (List.append_cancel_left t)
      exact ⟨τ,rfl,eq⟩

def block (φ : CNF) := doubleBits φ.encode

theorem cut {φ ψ : CNF} {z w : Bits} (legal : φ.Is3CNF) (full : ψ.Is3CNF)
    (e : block φ++z=pair ψ.encode w) :
    ∃ τ : CNF, ψ=φ++τ ∧ z=pair τ.encode w := by
  obtain ⟨r,m,t⟩ := peel e
  obtain ⟨τ,q,rfl⟩ := formula legal full m.symm
  exact ⟨τ,q,t⟩

theorem join (φ τ : CNF) (w : Bits) :
    block φ++pair τ.encode w = pair (φ++τ).encode w := by
  simp only [block,CNF.encode_append,pair,delimit,doubleBits,List.flatMap_append,List.append_assoc]

end Elevator.PrefixParse
#print axioms Elevator.PrefixParse.cut
