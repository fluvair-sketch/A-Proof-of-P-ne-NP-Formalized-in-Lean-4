import OwnPortFillData
import Mathlib.Data.List.Induction

/-! A boundary invariant for the actual bit scanner. Its accepting
state gives a complete CNF encoding, even when the bitstring being
scanned is a fragment of a longer input. -/
namespace CoastlineQ.Own.Port.Fill
open Complexity Complexity.SAT
open ThreeSAT.Syntax
open Needle (Bits)
noncomputable section

private def parsed (z : Bits) : TokenState → Prop
  | .invalid => True
  | .between k => ∃ (φ : CNF) (c : Clause), c.length = k.val ∧ z = φ.encode ++ c.encode
  | .inLit k => ∃ (φ : CNF) (c : Clause) (l : Lit), c.length = k.val ∧
      z = φ.encode ++ c.encode ++ doubleBits l.encodeRaw

private theorem longer (l : Lit) :
    doubleBits (Lit.mk l.sign (l.var+1)).encodeRaw = doubleBits l.encodeRaw ++ [true,true] := by
  simp only [Lit.encodeRaw,Unary.encode,List.replicate_succ',doubleBits_cons,
    List.cons_append]
  rw [doubleBits,List.flatMap_append]
  rfl

private theorem finish_lit (c : Clause) (l : Lit) :
    Clause.encode (c++[l]) = c.encode ++ doubleBits l.encodeRaw ++ [false,true] := by
  induction c with
  | nil => simp [Clause.encode_cons]
  | cons h t ih => simp only [List.cons_append,Clause.encode_cons,ih,List.append_assoc]

private theorem token {z : Bits} {s : TokenState} (p : parsed z s) (a : EncToken) :
    parsed (z ++ a.encode) (tokenStep s a) := by
  cases s with
  | invalid => trivial
  | between k =>
    obtain ⟨φ,c,n,rfl⟩ := p
    cases a with
    | bit b =>
      refine ⟨φ,c,⟨b,0⟩,n,?_⟩
      cases b <;> rfl
    | litSep => trivial
    | clauseSep =>
      rw [tokenStep]
      split
      · refine ⟨φ++[c],[],rfl,?_⟩
        simp only [CNF.encode_append,CNF.encode_cons,CNF.encode_nil,Clause.encode_nil,
          EncToken.encode,List.append_nil,List.append_assoc]
      trivial
  | inLit k =>
    obtain ⟨φ,c,l,n,rfl⟩ := p
    cases a with
    | bit b =>
      cases b
      · trivial
      refine ⟨φ,c,⟨l.sign,l.var+1⟩,n,?_⟩
      rw [longer,List.append_assoc]
      rfl
    | litSep =>
      rw [tokenStep]
      split
      · refine ⟨φ,c++[l],by simp [n],?_⟩
        simp only [finish_lit,EncToken.encode,List.append_assoc]
      trivial
    | clauseSep => trivial

private def progress (z : Bits) : BitState → Prop
  | .ready s => parsed z s
  | .half s b => ∃ u, z = u++[b] ∧ parsed u s

private theorem step {z : Bits} {s : BitState} (h : progress z s) (b : Bool) :
    progress (z++[b]) (bitStep s b) := by
  cases s with
  | ready s => exact ⟨z,rfl,h⟩
  | half s a =>
    obtain ⟨u,rfl,p⟩ := h
    have e : (tokenOfBits a b).encode = [a,b] := by cases a <;> cases b <;> rfl
    have ok := token p (tokenOfBits a b)
    rw [e] at ok
    rw [List.append_assoc]
    exact ok

theorem decode_syntax {z : Bits} (h : z ∈ ThreeSAT.Syntax.language) :
    ∃ φ : CNF, z = φ.encode := by
  have scan (u : Bits) : progress u (u.foldl bitStep bitStart) := by
    induction u using List.reverseRecOn with
    | nil => exact ⟨[],[],rfl,rfl⟩
    | append_singleton v b ih =>
      rw [List.foldl_append]
      exact step ih b
  have yes : z.foldl bitStep bitStart = bitStart := of_decide_eq_true h
  have done := scan z
  rw [yes] at done
  obtain ⟨φ,c,n,e⟩ := done
  have empty : c = [] := List.length_eq_zero_iff.mp n
  exact ⟨φ,by rw [e,empty,Clause.encode_nil,List.append_nil]⟩

private theorem reassemble (z u : Bits) (k : ℕ) (hit : (z.drop k).take u.length = u) :
    z = z.take k ++ (u ++ (z.drop k).drop u.length) := by
  have e := List.take_append_drop u.length (z.drop k)
  rw [hit] at e
  rw [e,List.take_append_drop]

theorem occurs_iff {φ : CNF} (h : φ.Is3CNF) (i j : ℕ) :
    occurs φ.encode i j ↔ pin i j false ∈ φ := by
  constructor
  · rintro ⟨k,_,left,hit,right⟩
    obtain ⟨p,a⟩ := decode_syntax left
    obtain ⟨s,b⟩ := decode_syntax right
    have eq : φ = p ++ ([pin i j false] ++ s) := by
      apply CNF.encode_injective
      rw [CNF.encode_append,CNF.encode_append,← a,← b]
      exact reassemble _ _ _ hit
    rw [eq]
    simp
  intro mem
  obtain ⟨p,s,eq⟩ : ∃ p s : CNF, φ = p ++ pin i j false :: s := List.append_of_mem mem
  have pre : p.Is3CNF := fun c m => h c (by rw [eq]; exact List.mem_append_left _ m)
  have post : s.Is3CNF := fun c m =>
    h c (by rw [eq]; exact List.mem_append_right p (List.mem_cons_of_mem _ m))
  have spell : φ.encode = p.encode ++ (encoded i j ++ s.encode) := by
    rw [encoded,← CNF.encode_append,← CNF.encode_append]
    exact congrArg CNF.encode eq
  rw [spell]
  refine ⟨p.encode.length,by simp only [List.length_append]; omega,?_,?_,?_⟩
  · rw [List.take_left]
    exact (ThreeSAT.Syntax.encode_mem_language_iff _).mpr pre
  · rw [List.drop_left,List.take_left]
  rw [List.drop_left,List.drop_left]
  exact (ThreeSAT.Syntax.encode_mem_language_iff _).mpr post

end
end CoastlineQ.Own.Port.Fill
#print axioms CoastlineQ.Own.Port.Fill.decode_syntax
#print axioms CoastlineQ.Own.Port.Fill.occurs_iff
