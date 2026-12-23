import IWindow

/-! The first source bit, the two equal-length branch choices and the
highest-address ambiguity on this *same* printed 3-CNF. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork
open Ports (Bits tile)
open scoped Classical
noncomputable section
variable {x y z w p : Bits}

structure Original (x : Bits) (φ : CNF) : Prop where
  code : x=φ.encode
  typed : φ.Is3CNF

theorem source (h : ThreeSAT.Witness x w) : ∃ φ, Original x φ := by
  obtain ⟨φ,e,_,_⟩ := h.1
  exact ⟨φ,e,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ h.2)⟩

def small (x y : Bits) := (y.drop 10).take (x.length+1)
theorem value (x y : Bits) (i : ℕ) (hi : i≤x.length) :
    Assignment.get (small x y) i=Assignment.get y (i+10) := by
  simp [Assignment.get,small,List.getElem?_take,show i<x.length+1 by omega,add_comm]

variable {φ : CNF}

theorem decode (h : Original x φ) (t : ThreeSAT.Witness (print x) y) :
    Allowed y ∧ ThreeSAT.Witness x (small x y) := by
  obtain ⟨ψ,e,_,ev⟩ := t.1
  have eq := CNF.encode_injective (e.symm.trans (built h.code));subst ψ
  obtain ⟨m,r⟩ := (eval φ y).mp ev
  refine ⟨m,⟨φ,h.code,by simp [small],?_⟩,by
    rw [h.code,ThreeSAT.Syntax.encode_mem_language_iff];exact h.typed⟩
  refine Eq.trans (b:=CNF.eval y (φ.mapVar (·+10))) ?_ r
  symm;apply CNF.eval_mapVar_eq
  intro c mem l hl
  exact (value _ _ _ (by
    rw [h.code]
    exact (Clause.var_le_maxVar hl).trans
      ((CNF.clause_maxVar_le_maxVar mem).trans (CNF.maxVar_le_encode_length _)))).symm

theorem write (h : ThreeSAT.Witness x w) (s : p.length=10) (m : Allowed (p++w)) :
    ThreeSAT.Witness (print x) (p++w) := by
  obtain ⟨φ,src⟩ := source h
  obtain ⟨ψ,e,len,t⟩ := h.1
  have eq := CNF.encode_injective (e.symm.trans src.code);subst ψ
  refine ⟨⟨_,built src.code,?_,(eval φ _).mpr ⟨m,?_⟩⟩,?_⟩
  · rw [List.length_append,s]
    have r := room src.code src.typed;omega
  · refine Eq.trans (b:=CNF.eval w φ) ?_ t
    apply CNF.eval_mapVar_eq
    intro c _ l _
    rw [Assignment.get,List.getElem?_append_right (by rw [s];omega),s,Nat.add_sub_cancel];rfl
  rw [built src.code,ThreeSAT.Syntax.encode_mem_language_iff];exact typed src.typed

theorem blank (h : ThreeSAT.Witness x []) : ThreeSAT.Witness (print x) [] := by
  obtain ⟨φ,src⟩ := source h
  obtain ⟨ψ,e,_,t⟩ := h.1
  have eq := CNF.encode_injective (e.symm.trans src.code);subst ψ
  refine ⟨⟨_,built src.code,Nat.zero_le _,(eval φ _).mpr ⟨?_,?_⟩⟩,?_⟩
  · exact ⟨rfl,rfl,fun e => False.elim (Bool.false_ne_true e),fun e => False.elim (Bool.false_ne_true e)⟩
  · exact (CNF.eval_mapVar_eq [] [] _ _ (fun _ _ _ _ => rfl)).trans t
  rw [built src.code,ThreeSAT.Syntax.encode_mem_language_iff];exact typed src.typed

def lead := List.replicate 10 true
theorem beyond (p : Bits) (s : p.length=10) (w : Bits) :
    Assignment.get (p++w) 10=Assignment.get w 0 := by
  rw [Assignment.get,List.getElem?_append_right s.le,s,Nat.sub_self];rfl

theorem rise (t : ThreeSAT.Witness x w) (h : Assignment.get w 0=true) :
    ThreeSAT.Witness (print x) (lead++w) := by
  apply write t rfl
  exact ⟨rfl,((beyond lead rfl w).trans h).symm,fun _ => (beyond lead rfl w).trans h,fun _ => rfl⟩

theorem first (blank' : ThreeSAT.Witness x []) : Guard.first (print x) ↔ Guard.first x := by
  constructor
  · obtain ⟨φ,src⟩ := source blank'
    rintro ⟨y,t,b⟩
    obtain ⟨m,ok⟩ := decode src t
    exact ⟨_,ok,(value x y 0 (Nat.zero_le _)).trans (m.active b)⟩
  rintro ⟨w,t,b⟩
  exact ⟨_,rise t b,rfl⟩
end
end KnotRoundTrip.Next.Floor
