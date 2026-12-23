import FlagCore
import OrderResult

/-! Append actual exact-three clauses to the existing marked
presentation. The old E(z) assignment window remains literally in
place. The first clique bit is complemented, so 111 followed by zeros
is the singleton {0}. The old switch is the first slack bit. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}

def startAt (z : W) := spare z+1
def site (z : W) (i : ℕ) := startAt z+i
def wire (G : Graph) (z : W) (i : ℕ) :=
  if i=0 then 2 else startAt z+G.size+(i-1)

def lit (z : W) (i : ℕ) : Lit := ⟨decide (i≠0),site z i⟩
def check (G : Graph) (z : W) (i j : ℕ) : Clause :=
  [(lit z i).neg,(lit z j).neg,if G.exclude i j then (lit z j).neg else lit z j]
def rule (G : Graph) (z : W) (i : ℕ) : Clause :=
  [Lit.negVar (wire G z i),lit z i,Lit.pos (wire G z (i+1))]
def terminal (G : Graph) (z : W) : Clause :=
  List.replicate 3 (Lit.negVar (wire G z G.size))
def pairs (G : Graph) (z : W) := (List.range G.size).flatMap fun i =>
  (List.range G.size).map (check G z i)
def gadget (G : Graph) (z : W) :=
  terminal G z :: ((List.range G.size).map (rule G z)++pairs G z)
def formula (G : Graph) (d : Bool) (z : W) : CNF := Spot.Ordered.print d z++gadget G z
def text (G : Graph) (d : Bool) (z : W) := (formula G d z).encode

theorem typed (G : Graph) (d : Bool) (z : W) : (formula G d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with p|p
  · exact Spot.Ordered.exact d z c p
  rcases List.mem_cons.mp p with rfl|s
  · rfl
  rcases List.mem_append.mp s with q|q
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp q;rfl
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp q
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp e;rfl

theorem same_length (G : Graph) (z : W) (d : Bool) :
    (text G d z).length=(code false z).length+(CNF.encode (gadget G z)).length := by
  rw [text,formula,CNF.encode_append,List.length_append]
  change (code d z).length+_ = _
  rw [Spot.Ordered.len,Spot.Ordered.len]

theorem ceiling (G : Graph) (d : Bool) (z : W) :
    wire G z G.size<width (formula G d z) := by
  have v : terminal G z∈formula G d z := List.mem_append_right _ List.mem_cons_self
  have h : Lit.negVar (wire G z G.size)∈terminal G z := List.mem_cons_self
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar h).trans
    (CNF.clause_maxVar_le_maxVar v)).trans (CNF.maxVar_le_encode_length _))
theorem before (G : Graph) (z : W) : 3<startAt z ∧ startAt z≤wire G z G.size := by
  have l := (Spot.space z).1
  have t := G.pos
  rw [wire,ite_eq_right t.ne']
  unfold startAt;omega

theorem row_index (z : W) (i : ℕ) :
    3<site z i ∧ spare z<site z i := by
  have v := (Spot.space z).1;unfold site startAt;omega
theorem lead (G : Graph) (z : W) : wire G z 0=2 := rfl
theorem separate (G : Graph) (z : W) (i : ℕ) :
    wire G z i≠wire G z (i+1) := by
  have := (before G z).1
  cases i <;> simp [wire] <;> omega
theorem away (z : W) (k : i<G.size) (j : ℕ) : site z i≠wire G z j := by
  have := (before G z).1
  unfold site wire;split_ifs <;> omega

def bit (a : TotalAssignment) (z : W) (i : ℕ) := Lit.evalTotal a (lit z i)
def qualifies (G : Graph) (z : W) (a : TotalAssignment) :=
  a (wire G z G.size)=false ∧
  (∀ i, i<G.size → a (wire G z i)=false ∨ bit a z i=true ∨ a (wire G z (i+1))=true) ∧
  ∀ i, i<G.size → ∀ j, j<G.size → G.exclude i j=true → bit a z i=false ∨ bit a z j=false

theorem val_bit (a : TotalAssignment) (z : W) (i : ℕ) :
    bit a z i=(if i=0 then !a (site z i) else a (site z i)) := by
  by_cases h : i=0 <;> simp [bit,lit,Lit.evalTotal,h]

theorem pair_iff (G : Graph) (z : W) (i j : ℕ) (a : TotalAssignment) :
    Clause.evalTotal a (check G z i j)=true ↔
      (G.exclude i j=true → bit a z i=false ∨ bit a z j=false) := by
  cases t : G.exclude i j <;>
    simp only [check,t,ite_true,Bool.false_eq_true,ite_false,Clause.evalTotal,
       List.any_cons,List.any_nil,Lit.evalTotal_neg_internal,bit] <;>
    cases Lit.evalTotal a (lit z i) <;> cases Lit.evalTotal a (lit z j) <;> decide

theorem chain_iff (G : Graph) (z : W) (i : ℕ) (a : TotalAssignment) :
    Clause.evalTotal a (rule G z i)=true ↔
    a (wire G z i)=false ∨ bit a z i=true ∨ a (wire G z (i+1))=true := by
  simp [rule,Clause.evalTotal,bit]

theorem logic (G : Graph) (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (formula G d z)=true ↔
    CNF.evalTotal a (Spot.Ordered.print d z)=true ∧ qualifies G z a := by
  rw [formula,Pinned.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  have last : Clause.evalTotal a (terminal G z)=true ↔ a (wire G z G.size)=false := by
    simp [Clause.evalTotal,terminal,List.replicate_succ]
  simp only [gadget,CNF.evalTotal,List.all_cons,List.all_eq_true,Bool.and_eq_true,
    last,List.mem_append,List.mem_map,List.mem_range,pairs,List.mem_flatMap,
    or_imp,forall_and,forall_exists_index,and_imp,qualifies]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun i h => (chain_iff _ _ _ _).mp (u _ i h rfl),
      fun i h j g => (pair_iff _ _ _ _ _).mp (v _ i h j g rfl)⟩
  rintro ⟨u,v⟩
  exact ⟨fun _ i h e => e ▸ (chain_iff _ _ _ _).mpr (u i h),
    fun _ i h j g e => e ▸ (pair_iff _ _ _ _ _).mpr (v i h j g)⟩

end
end KnotRoundTrip.Next.Flags
