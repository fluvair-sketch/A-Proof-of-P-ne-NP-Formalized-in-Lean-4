import CCompare

/-! Movable true terminal of the original Thread.Built formulas.
The zero of the greatest address is in the second position of a 10
pair. pairFst stops there, and the omitted assignment bit defaults
to false. The public exact rule uses only the first encoded literal. -/
namespace KnotRoundTrip.Next.Peak
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best Public ports Built)
open Plain (price sound matching)
open Stars (W)
open VerifierLift.Public (force force_iff)
open scoped Classical
noncomputable section

variable {n : ℕ}

def form (i : Fin n) : CNF := [force i.val false,Needle.capClause (n-i.val)]
def source (i : Fin n) := (form i).encode
def span (n : ℕ) := 2*(6*n+28)+6
def endPart (i t : ℕ) : W := List.replicate (2*i) true ++ true::false::List.replicate t true
def rest (i : Fin n) := span n-(2*i.val+3)
def addr (i : Fin n) := true::endPart i.val (rest i)
def tape (i j : Fin n) := pair (source i) (addr j)

theorem legal (i : Fin n) : (form i).Is3CNF := by
  intro c h
  simp only [form,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

theorem length (i : Fin n) : (source i).length=6*n+28 := by
  simp only [source,form,force,Needle.capClause,CNF.length_encode,Clause.length_encode,
    List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  omega

theorem width (i : Fin n) : (addr i).length=span n := by
  simp only [addr,endPart,List.length_append,List.length_cons,List.length_replicate,rest,span];omega

theorem fit (i j : Fin n) : addr j∈ports (source i) := by
  rw [Thread.allowed,width,Shores.span,length];rfl

theorem payload (i t : ℕ) : pairFst (endPart i t)=List.replicate i true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show endPart (i+1) t=true::true::endPart i t by
      simp only [endPart,Nat.mul_succ,List.replicate_succ,List.cons_append],
      pairFst,ih,List.replicate_succ]

theorem inject : Function.Injective (@addr n) := by
  intro a b eq
  have h : pairFst (endPart a.val (rest a))=pairFst (endPart b.val (rest b)) :=
    congrArg Shores.payload eq
  rw [payload,payload] at h
  exact Fin.ext (by simpa using congrArg List.length h)

theorem ceiling (w : W) (t : ℕ) (len : w.length=t) : w ≤ List.replicate t true := by
  subst t
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [List.length_cons,List.replicate_succ]
    cases a
    · exact le_of_lt (List.Lex.rel (by decide : false<true))
    rcases ih.eq_or_lt with e|l
    · exact (congrArg (List.cons true) e).le
    exact le_of_lt (List.Lex.cons l)

theorem upper (i t : ℕ) (w : W) (len : w.length=2*i+2+t)
    (low : Assignment.get (pairFst w) i=false) : w≤endPart i t := by
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,_|⟨b,u⟩⟩
    · simp at len;omega
    · simp at len;omega
    change a::b::u ≤ true::false::List.replicate t true
    cases a
    · exact le_of_lt (List.Lex.rel (by decide : false<true))
    cases b
    · simp only [List.length_cons] at len
      rcases (ceiling u t (by omega)).eq_or_lt with h|h
      · rw [h]
      · exact le_of_lt (List.Lex.cons (List.Lex.cons h))
    · exact (Bool.false_ne_true low.symm).elim
  | succ i ih =>
    have shape : endPart (i+1) t=true::true::endPart i t := by
      simp only [endPart,Nat.mul_succ,List.replicate_succ,List.cons_append]
    rw [shape]
    rcases w with _|⟨a,_|⟨b,u⟩⟩
    · simp at len;omega
    · simp at len;omega
    cases a
    · exact le_of_lt (List.Lex.rel (by decide : false<true))
    cases b
    · exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))
    simp only [List.length_cons] at len
    have small : Assignment.get (pairFst u) i=false := low
    rcases (ih u (by omega) small).eq_or_lt with h|h
    · rw [h]
    · exact le_of_lt (List.Lex.cons (List.Lex.cons h))

theorem eval (i : Fin n) (w : W) :
    CNF.eval w (form i)=true ↔ Assignment.get w i.val=false := by
  have always (j) : Clause.eval w (Needle.capClause j)=true := by
    simp [Needle.capClause,Clause.eval,Lit.eval]
  simp [form,always,force_iff]

theorem highest (i : Fin n) : best (source i) (addr i) := by
  have h := Thread.allowed.mp (fit i i)
  constructor
  · refine ⟨h,.inr ⟨rfl,⟨⟨form i,rfl,?_,?_⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal _)⟩⟩⟩
    · change (pairFst (endPart i.val (rest i))).length≤(source i).length+1
      rw [payload,List.length_replicate,length];omega
    · apply (eval _ _).mpr
      change Assignment.get (pairFst (endPart i.val (rest i))) i.val=false
      rw [payload,Assignment.get,List.getElem?_eq_none (by simp)];rfl
  · rintro a ⟨len,z|⟨one,ok⟩⟩
    · rw [z]
      exact (Thread.preferred (Shores.repeated_side _ _) (show Shores.side (addr i)=true from rfl)
        (by rw [Shores.repeated,List.length_replicate,Shores.span];omega)).le
    obtain ⟨⟨φ,e,_,yes⟩,_⟩ := ok
    have code : form i=φ := CNF.encode_injective e
    subst φ
    have l := (eval i _).mp yes
    cases a with
    | nil => simp [Shores.span] at len
    | cons b w =>
      change b=true at one
      subst b
      rw [List.length_cons,Shores.span,length] at len
      have cmp := upper i.val (rest i) w (by unfold rest span;omega) l
      rcases cmp.eq_or_lt with u|u
      · rw [u];exact le_rfl
      exact le_of_lt (List.Lex.cons u)

theorem hole {i j : Fin n} {y : W} (b : Built (source i) y) :
    Shores.hole y (addr j) ↔ j=i :=
  (Thread.singleton b ((Thread.missing b _).mpr (highest i)) _).trans inject.eq_iff

theorem alive {i j : Fin n} {y : W} (b : Built (source i) y) (ne : j≠i) :
    Stars.live y (addr j) := by
  have vertex := (b.2.1 _).mpr (Thread.allowed.mp (fit i j))
  exact Classical.byContradiction fun no => ne ((hole b).mp ⟨vertex,no⟩)

theorem shape (i : Fin n) :
    addr i=List.replicate (2*i.val+2) true ++ false::List.replicate (rest i) true := by
  have e (k : ℕ) (w : W) :
      List.replicate k true ++ true::w=true::(List.replicate k true++w) := by
    induction k <;> simp_all [List.replicate_succ]
  rw [addr,endPart,List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,e]

theorem alternate (i j : Fin n) : PairedCone.Alternate (addr i) (addr j) := by
  have val (u : Fin n) (p : ℕ) (odd : p%2=1) (h : p < span n) : (addr u)[p]?=some true := by
    rw [shape]
    by_cases a : p<2*u.val+2
    · rw [List.getElem?_append_left (by simpa using a)];simp [a]
    rw [List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate]
    obtain ⟨q,e⟩ : ∃ q, p-(2*u.val+2)=q+1 := ⟨p-(2*u.val+2)-1,by omega⟩
    rw [e,List.getElem?_cons_succ,List.getElem?_replicate,ite_eq_left (by unfold rest;omega)]
  refine ⟨by rw [width,width],by rw [width];unfold span;omega,fun p odd => ?_⟩
  by_cases h : p < span n
  · rw [val _ p odd h,val _ p odd h]
  rw [List.getElem?_eq_none (by rw [width];omega),List.getElem?_eq_none (by rw [width];omega)]

end
end KnotRoundTrip.Next.Peak
