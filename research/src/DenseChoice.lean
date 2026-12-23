import SpotCost
import TwinTime

/-! One k-variable address, one of 4k site wires. Two wires per
selected bit, with complementary indices. Every printed row carries
k independent bits at constant total length for that k. The auxiliary
clauses enforcing at most one chosen wire are shared by the whole board.
These are ordinary CNF data in the middle. The generated endpoint
will still be Spot.form, an exact 3-CNF. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Vec (k : ℕ) := Fin k → Bool
abbrev Table (k : ℕ) := Vec k → Vec k
abbrev Wire (k : ℕ) := Fin k × Bool × Bool
variable {k : ℕ}

def atWire (w : Wire k) := k+4*w.1.val+
  if w.2.1 then (if w.2.2 then 2 else 1) else (if w.2.2 then 3 else 0)
def addr (k : ℕ) (a : TotalAssignment) : Vec k := fun i => a i.val
def select (a : TotalAssignment) (v : Vec k) :=
  ∃ i : Fin k, ∃ b, a (atWire (i,v i,b))=true
def exclusive (k : ℕ) (a : TotalAssignment) :=
  ∀ p q : Wire k, a (atWire p)=true → a (atWire q)=true → p=q

def guard (p : Vec k) : Clause :=
  (List.finRange k).map (fun i => ⟨!(p i),i.val⟩)
def offer (i : Fin k) (b : Bool) : Clause :=
  [Lit.pos (atWire (i,b,false)),Lit.pos (atWire (i,b,true))]
def options (v : Vec k) : Clause :=
  (List.finRange k).flatMap (fun i => offer i (v i))
def row (p v : Vec k) : Clause := guard p ++ options v
def rows (k : ℕ) := (Finset.univ : Finset (Vec k)).toList
def half (u : Table k) : CNF := (rows k).map (fun p => row p (u p))
def ban (p : Wire k × Wire k) : Clause :=
  [Lit.negVar (atWire p.1),⟨decide (p.1=p.2),atWire p.2⟩]
def pairs (k : ℕ) := (Finset.univ : Finset (Wire k × Wire k)).toList
def fence (k : ℕ) : CNF := (pairs k).map ban

theorem bounds (w : Wire k) : k≤atWire w ∧ atWire w<5*k := by
  obtain ⟨i,a,b⟩ := w
  have t := i.isLt
  cases a <;> cases b <;> simp only [atWire,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem different : Function.Injective (@atWire k) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ e
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [atWire,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq,Fin.ext_iff] at e ⊢ <;>
    first | omega | simp_all

theorem test_guard (a : TotalAssignment) (p : Vec k) :
    Clause.evalTotal a (guard p)=true ↔ p≠addr k a := by
  rw [guard,Clause.evalTotal,List.any_eq_true]
  constructor
  · rintro ⟨l,h,t⟩ same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    subst p
    simp [Lit.evalTotal,addr] at t
  intro ne
  obtain ⟨i,v⟩ := Function.ne_iff.mp ne
  refine ⟨_,List.mem_map.mpr ⟨i,by simp,rfl⟩,?_⟩
  change p i≠a i.val at v
  change (a i.val == !(p i))=true
  cases h : p i <;> cases t : a i.val <;> simp_all

theorem test_options (a : TotalAssignment) (v : Vec k) :
    Clause.evalTotal a (options v)=true ↔ select a v := by
  rw [Clause.evalTotal,options,List.any_eq_true]
  constructor
  · rintro ⟨l,t,h⟩
    obtain ⟨i,_,r⟩ := List.mem_flatMap.mp t
    simp only [offer,List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl
    · exact ⟨i,false,by simpa using h⟩
    exact ⟨i,true,by simpa using h⟩
  rintro ⟨i,b,h⟩
  exact ⟨Lit.pos (atWire (i,v i,b)),List.mem_flatMap.mpr
    ⟨i,by simp,by cases b <;> simp [offer]⟩,by simpa using h⟩

theorem test_row (a : TotalAssignment) (p v : Vec k) :
    Clause.evalTotal a (row p v)=true ↔ p≠addr k a ∨ select a v := by
  have e : Clause.evalTotal a (row p v)=
      (Clause.evalTotal a (guard p) || Clause.evalTotal a (options v)) := List.any_append
  rw [e,Bool.or_eq_true,test_guard,test_options]

theorem test_half (a : TotalAssignment) (u : Table k) :
    CNF.evalTotal a (half u)=true ↔ select a (u (addr k a)) := by
  simp only [half,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,
    rows,Finset.mem_toList,Finset.mem_univ,forall_const,test_row]
  constructor
  · exact fun h => (h _).resolve_left (not_not.mpr rfl)
  intro t p
  by_cases e : p=addr k a
  · subst p;exact .inr t
  exact .inl e

theorem test_ban (a : TotalAssignment) (p q : Wire k) :
    Clause.evalTotal a (ban (p,q))=true ↔
    (a (atWire p)=true → a (atWire q)=true → p=q) := by
  by_cases e : p=q
  · subst q
    simp [ban,Clause.evalTotal,Lit.evalTotal,Lit.negVar]
  cases h : a (atWire p) <;> cases t : a (atWire q) <;>
    simp [ban,Clause.evalTotal,Lit.evalTotal,Lit.negVar,e,h,t]

theorem test_fence (a : TotalAssignment) (k : ℕ) :
    CNF.evalTotal a (fence k)=true ↔ exclusive k a := by
  simp only [fence,CNF.evalTotal,List.all_map,List.all_eq_true,Function.comp_apply,
    pairs,Finset.mem_toList,Finset.mem_univ,forall_const,Prod.forall,test_ban,exclusive]

end
end KnotRoundTrip.Next.Dense
