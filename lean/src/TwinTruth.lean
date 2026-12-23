import TwinBoardSAT
import GMax

/-! Preservation of the actual SAT predicate, not of a surrogate
answer manufactured by an oracle. A satisfying assignment on the left
is still satisfying on the right. The other inclusion can fail. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {x m w : W} {φ : CNF}

theorem stretch (φ : CNF) : φ.encode.length≤(φ.mapVar (·+2)).encode.length := by
  have c (u : Clause) : u.encode.length≤(u.mapVar (·+2)).encode.length := by
    induction u with
    | nil => exact le_rfl
    | cons l u ih =>
      change _≤(Clause.encode (l.mapVar (·+2)::Clause.mapVar (·+2) u)).length
      rw [Clause.encode_cons,Clause.encode_cons]
      simp only [List.length_append,Lit.encodeRaw_length,doubleBits_length,Lit.mapVar]
      omega
  induction φ with
  | nil => exact le_rfl
  | cons a t ih =>
    have h := c a
    rw [CNF.mapVar_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append];omega

theorem check (e : ThreeSAT.reduction m=φ.encode) (h : φ.Is3CNF) (s : Bool) (w : W) :
    ThreeSAT.Witness (text m s) w ↔ w.length≤size m+1 ∧
    CNF.eval w (φ.mapVar (·+2))=true ∧ Assignment.get w 1=true ∧
      (Assignment.get w 0=true → s=true) := by
  rw [←length m s,writes e,VerifierLift.Control.witness_iff (well h s),
    body,CNF.eval_append,Bool.and_eq_true,Hub.eval,and_iff_right rfl]

theorem extend (yes : m∈SAT.language) (s : Bool) :
    ∃ w, ThreeSAT.Witness (text m s) (s::true::w) := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  obtain ⟨w,⟨ψ,eq,l,t⟩,_⟩ := (ThreeSAT.mem_language_iff_witness _).mp
    ((ThreeSAT.mem_language_iff_reduction_mem m).mp yes)
  have p := CNF.encode_injective (e.symm.trans eq)
  subst ψ
  refine ⟨w,(check e h s _).mpr ⟨?_,?_,rfl,fun r => r⟩⟩
  · have a := stretch φ
    rw [e] at l
    rw [List.length_cons,List.length_cons,size,core,e,CodeWindows.shift_formula];omega
  exact (CNF.eval_mapVar_eq _ w _ φ (fun _ _ _ _ => rfl)).trans t

theorem same_answer (m : W) (s : Bool) : text m s∈ThreeSAT.language ↔ m∈SAT.language := by
  rw [ThreeSAT.mem_language_iff_witness]
  constructor
  · obtain ⟨φ,e,h⟩ := Lift.canonical m
    rintro ⟨w,p⟩
    have t : (φ.mapVar (·+2)).Satisfiable := ⟨w,((check e h s w).mp p).2.1⟩
    rw [ThreeSAT.mem_language_iff_reduction_mem,e,ThreeSAT.encode_mem_language_iff]
    exact ⟨h,t.of_mapVar⟩
  intro yes
  obtain ⟨w,p⟩ := extend yes s
  exact ⟨_,p⟩

theorem relax (t : ThreeSAT.Witness (text m false) w) :
    ThreeSAT.Witness (text m true) w := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  obtain ⟨l,y,a,_⟩ := (check e h _ w).mp t
  exact (check e h _ w).mpr ⟨l,y,a,fun _ => rfl⟩

theorem candidates (p : Thread.candidate (text m false) w) :
    Thread.candidate (text m true) w := by
  refine ⟨by rw [Shores.span,length,←length m false];exact p.1,?_⟩
  rcases p.2 with a|⟨s,v⟩
  · left;rw [Shores.repeated,Shores.span,length,←length m false];exact a
  exact .inr ⟨s,relax v⟩

theorem fixed (m : W) : ¬Guard.first (text m false) := by
  obtain ⟨φ,e,h⟩ := Lift.canonical m
  rintro ⟨w,v,a⟩
  exact Bool.false_ne_true (((check e h _ w).mp v).2.2.2 a)
theorem open_right (yes : m∈SAT.language) : Guard.first (text m true) := by
  obtain ⟨w,v⟩ := extend yes true
  exact ⟨_,v,rfl⟩

theorem order (yes : m∈SAT.language) {a b : W}
    (p : Thread.best (text m false) a) (q : Thread.best (text m true) b) :
    a<b ∧ Thread.candidate (text m true) a ∧ ¬Thread.candidate (text m false) b := by
  obtain ⟨w,t,u⟩ := open_right yes
  have l := Guard.lower (fixed m) p.1
  have common : Guard.start (text m false)=Guard.start (text m true) := by
    rw [Guard.start,Guard.start,Shores.span,Shores.span,length,length]
  have r := Guard.higher t u
  have lt := l.trans_lt ((common.trans_lt r).trans_le (q.2 _ (Shape.accepted t)))
  exact ⟨lt,candidates p.1,fun f => not_lt_of_ge (p.2 b f) lt⟩

end
end KnotRoundTrip.Next.Twin
