import EData
import TapeCodes

/-! One common, native exact 3-CNF. Its variables are all the controls,
the branch, a true sentinel, then the original variables. The duplicate
body and the final tautology implement length alignment only. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT BarrierRoundTrip SixPorts LivePairs
open scoped Classical
noncomputable section

def offset (L : ℕ) := width L+2
def variableAt (L i : ℕ) := i+offset L
def force (m v : ℕ) (b : Bool) : Clause := [Lit.negVar m,⟨b,v⟩,⟨b,v⟩]
def require (L : ℕ) : CNF :=
  [[Lit.pos (width L+1),Lit.pos (width L+1),Lit.pos (width L+1)],
   force (slot 0) (width L) false,force (slot 1) (width L) true]
def rule (L i : ℕ) : CNF :=
  [force (lane L i 0) (variableAt L i) false,
   force (lane L i 1) (variableAt L i) true,
   [Lit.negVar (lane L i 2),Lit.negVar (variableAt L i),Lit.pos (width L)],
   [Lit.negVar (lane L i 2),Lit.pos (variableAt L i),Lit.negVar (width L)]]
def controls (L : ℕ) := require L ++ (List.range L).flatMap (rule L)
def body (L : ℕ) (φ : CNF) := controls L ++ φ.mapVar (·+offset L)
def clasp : CNF := [[Lit.pos 0,Lit.negVar 0,Lit.pos 0]]
def formula (L : ℕ) (φ : CNF) := body L φ ++ body L φ ++ clasp

def limit (x : Bits) := x.length+1
def mainWord (x : Bits) := (controls (limit x)).encode ++ CodeWindows.shift (offset (limit x)) x
def paper (x : Bits) := mainWord x ++ mainWord x ++ clasp.encode
def stage (a : Role) (q : Query) : Query := (paper q.1,head a (limit q.1) q.2)

theorem builds {x : Bits} {φ : CNF} (e : x=φ.encode) :
    paper x=(formula (limit x) φ).encode := by
  subst x
  simp only [paper,mainWord,formula,body,CNF.encode_append,CodeWindows.shift_formula]

theorem exact3 {φ : CNF} (h : φ.Is3CNF) (L : ℕ) : (formula L φ).Is3CNF := by
  have pairs {p q : CNF} (a : p.Is3CNF) (b : q.Is3CNF) : (p++q).Is3CNF :=
    fun c m => (List.mem_append.mp m).elim (a c) (b c)
  have front : (require L).Is3CNF := by simp [require,force]
  have middle : (controls L).Is3CNF := by
    refine pairs front ?_
    intro c m
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp m
    have good : (rule L i).Is3CNF := by simp [rule,force]
    exact good _ hi
  have one : (body L φ).Is3CNF := pairs middle (h.mapVar _)
  exact pairs (pairs one one) (by simp [clasp])

private theorem even_clause (c : Clause) : c.encode.length%2=0 := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [Clause.encode_cons,List.length_append,List.length_append,doubleBits_length,
      List.length_cons,List.length_cons,List.length_nil];omega

theorem even (φ : CNF) : φ.encode.length%2=0 := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    have e := even_clause c
    rw [CNF.encode_cons,List.length_append,List.length_append,
      List.length_cons,List.length_cons,List.length_nil];omega

theorem alignment {x : Bits} {φ : CNF} (e : x=φ.encode) : (paper x).length%4=2 := by
  rw [builds e,formula,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,show clasp.encode.length=14 from rfl]
  have a := even (body (limit x) φ);omega

theorem room (x : Bits) : offset (limit x)+limit x ≤ (paper x).length+1 := by
  have a : width (limit x)+1 ≤ (controls (limit x)).encode.length := by
    let L := limit x
    let c : Clause := [Lit.pos (width L+1),Lit.pos (width L+1),Lit.pos (width L+1)]
    have r : c∈controls L := List.mem_append_left _ List.mem_cons_self
    have v := Clause.var_le_maxVar (show Lit.pos (width L+1)∈c from List.mem_cons_self)
    exact v.trans ((CNF.clause_maxVar_le_maxVar r).trans (CNF.maxVar_le_encode_length _))
  rw [paper,List.length_append,List.length_append,mainWord,List.length_append]
  unfold offset width at *;omega

theorem semantics (L : ℕ) (φ : CNF) (w : Bits) :
    CNF.eval w (formula L φ) = true ↔
    CNF.eval w (controls L)=true ∧ CNF.eval w (φ.mapVar (·+offset L))=true := by
  have t : CNF.eval w clasp=true := by
    cases e : Assignment.get w 0 <;> simp [clasp,Clause.eval,Lit.eval,Lit.pos,Lit.negVar,e]
  simp only [formula,CNF.eval_append,t,Bool.and_true,Bool.and_self]
  rw [body,CNF.eval_append,Bool.and_eq_true]

end
end KnotRoundTrip.Next.Ports
