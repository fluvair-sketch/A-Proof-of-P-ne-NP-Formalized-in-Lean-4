import PickRelay
import PickIssue

/-! Two length-40 formulae differing in a single literal polarity.
The public board, the highest ticket, the extreme assignments and
all two-coordinate supports agree. -/
namespace KnotRoundTrip.Next.Shore.Duo
open Complexity Complexity.SAT BarrierRoundTrip
open Chambers.Geo (Space cube unit corner line along)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {d e : Bool} {a : TotalAssignment} {s z : Bits} {p q : Space}

def form (d : Bool) : CNF :=
  [[Lit.negVar 0,Lit.pos 2,⟨d,1⟩],[Lit.pos 0,Lit.negVar 2,Lit.negVar 1]]
def word (d : Bool) := (form d).encode
def clause (d Z Y X : Bool) :=
  if d then Square.rule true Z Y X else (Y=true → Z=X)
theorem truth (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (form d)=true ↔ clause d (a 0) (a 1) (a 2) := by
  simp only [form,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.negVar,Lit.pos,List.all_cons,
    List.all_nil,List.any_cons,List.any_nil,clause,Square.rule]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases d <;> decide
theorem pairs (d x y : Bool) :
    (∃ z, clause d x y z) ∧ (∃ z, clause d x z y) ∧ (∃ z, clause d z x y) := by
  unfold clause Square.rule
  cases d <;> cases x <;> cases y <;> decide
theorem extremes (d x : Bool) : CNF.evalTotal (fun _ => x) (form d)=true := by
  apply (truth d _).mpr;cases d <;> cases x <;> simp [clause,Square.rule]
theorem three (d : Bool) : (form d).Is3CNF := by
  intro c t;simp [form] at t
  rcases t with rfl|rfl <;> rfl
theorem length (d : Bool) : (word d).length=40 := by cases d <;> rfl
theorem yes (d : Bool) : word d∈ThreeSAT.language := by
  rw [word,ThreeSAT.encode_mem_language_iff]
  exact ⟨three _,(CNF.satisfiable_iff_functionSatisfiable_internal _).mpr
    ⟨_,extremes _ true⟩⟩
theorem empty (d : Bool) : Overall.compress (word d) = Overall.fixed [] := by
  have b : Overall.free (word d) 0 := fun _ _ v =>
    (Overall.semantic (three d) _ _).mpr ⟨_,extremes _ v,rfl⟩
  have n : Overall.count (word d)=0 := Nat.eq_zero_of_le_zero (Overall.least (yes d) b)
  have q (v) : Overall.column v (word d)=[] :=
    List.length_eq_zero_iff.mp ((Overall.shape _ _).trans n)
  rw [Overall.compress,q,q];rfl

def top := Shape.encode 86 (Assignment.ofFn 41 (fun _ => true))
theorem peak (d : Bool) : Thread.best (word d) top := by
  let x := word d
  let b := Assignment.ofFn (x.length+1) (fun _ => true)
  have full : ThreeSAT.Witness x b := by
    rw [show x=(form d).encode from rfl,Inside.Channel.truth (three d),←CNF.evalTotal_get_internal]
    refine ⟨(Assignment.ofFn_length _ _).le,?_⟩
    change CNF.evalTotal (Assignment.get (Assignment.ofFn (Chambers.width (form d)) (fun _ => true))) (form d)=true
    rw [Filling.writes];exact (Chambers.full (extremes d true)).2
  obtain ⟨h,a,_⟩ := Thread.max_unique x
  obtain ⟨_,y,r⟩ := Twin.canonical a (yes d)
  have j : (Shores.payload h).length≤b.length := by
    unfold b; rw [Assignment.ofFn_length];exact ThreeSAT.witness_length_le _ _ y
  have t (i : ℕ) (l : i<b.length) : Assignment.get b i=true := by
    unfold b at l ⊢
    rw [Assignment.ofFn_length] at l
    exact Assignment.ofFn_get _ l
  have hi := Overall.Fold.cap j (t _)
    (fun i p _ _ => t _ (p.trans_le j)) (Shores.span x)
  have m := r.trans_le hi
  have low := a.2 _ (Shape.accepted full)
  have eq : h=Shape.encode (Shores.span x) b := le_antisymm m low
  have l : x.length=40 := length d
  change Thread.best x _
  rw [show top=Shape.encode (Shores.span x) b by simp [b,Shores.span,l,top],←eq]
  exact a

end
end KnotRoundTrip.Next.Shore.Duo
