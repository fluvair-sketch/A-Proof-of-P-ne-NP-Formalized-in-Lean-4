import ApexInput
import TripletProblem

/-! A public second expansion. The nine local fields are, in
order, the 4 and 2 digits, an auxiliary, the 8 and 1 digits,
two enables, the side, and the tag. Signs p and q touch only
the side literal of the fourth and fifth clauses. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def rules (p q : Bool) : CNF :=
  [[.negVar 3,.negVar 0,.negVar 0],
   [.negVar 3,.negVar 1,.negVar 1],
   [.negVar 3,.negVar 4,.pos 6],
   [⟨p,7⟩,.negVar 8,.pos 2],
   [⟨q,7⟩,.negVar 2,.pos 5]]
def enabled (p q : Bool) (a : TotalAssignment) :=
  (a 3=true → a 0=false) ∧ (a 3=true → a 1=false) ∧
  (a 3=true → a 4=true → a 6=true) ∧
  (a 7≠p → a 8=true → a 2=true) ∧ (a 7≠q → a 2=true → a 5=true)
def piece (p q : Bool) (z : Bits) :=
  rules p q ++ (Overall.Expand.core (Overall.Expand.challenge z)).mapVar (·+3)
def formula (p q : Bool) (z : Bits) :=
  Overall.base z ++ (piece p q z).mapVar (·+Overall.N z)
def emit (p q : Bool) (z : Bits) := (formula p q z).encode
def safe (p q : Bool) (z : Bits) (a : TotalAssignment) :=
  enabled p q a ∧ CNF.evalTotal (skip 3 a) (Overall.Expand.core (Overall.Expand.challenge z))=true

theorem logic (p q : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (rules p q)=true ↔ enabled p q a := by
  simp only [rules,enabled,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,
    Lit.pos,Lit.negVar,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false,and_true]
  grind (splits := 30)

theorem typed (p q : Bool) (z : Bits) : (formula p q z).Is3CNF := by
  have t : (piece p q z).Is3CNF := by
    intro c k
    rcases List.mem_append.mp k with h|h
    · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (CNF.to3Aux_is3CNF (Overall.Expand.start (Overall.Expand.challenge z))
      (Overall.Expand.family (Overall.Expand.challenge z))).mapVar (·+3) _ h
  intro c e
  rcases List.mem_append.mp e with h|h
  · exact Overall.typed _ _ h
  exact t.mapVar _ _ h
theorem reads (p q : Bool) (z : Bits) (u : TotalAssignment) :
    CNF.evalTotal u (formula p q z)=true ↔
      Overall.legal z u ∧ safe p q z (inside z u) := by
  rw [formula,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,
    Overall.rows,piece,Pinned.eval_append,Bool.and_eq_true,logic,TapeCuts.eval_shift]
  rfl

theorem combine (g : Overall.legal z u) (k : safe p q z v) :
    CNF.evalTotal (join z u v) (formula p q z)=true :=
  (reads _ _ _ _).mpr ⟨Overall.transfer g (fun _ e => ite_eq_left e),by rw [read_all];exact k⟩
theorem fast (p q : Bool) : emit p q∈FP := by
  have arm : (fun z => (piece p q z).encode)∈FP := by
    have r := Cobham.appendFn_mem_FP (constFn_mem_FP (rules p q).encode)
      (CodeWindows.shift_fp (UnaryFn.const 3) Overall.Expand.core_fp)
    exact mem_FP_of_eq r fun z => by simp only [piece,CNF.encode_append,CodeWindows.shift_formula]
  have r := Cobham.appendFn_mem_FP Overall.base_fp
    (CodeWindows.shift_fp Overall.size_fp arm)
  exact mem_FP_of_eq r fun z => by simp only [emit,formula,CNF.encode_append,CodeWindows.shift_formula]

theorem equal_size (z : Bits) (p q r s : Bool) : (emit p q z).length=(emit r s z).length := by
  simp only [emit,formula,CNF.encode_append,List.length_append,piece,CNF.mapVar,List.map_append,
    rules,List.map_cons,List.map_nil,Clause.mapVar,CNF.encode_cons,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.mapVar,Lit.encodeRaw_length]

end
end KnotRoundTrip.Next.Shore.Apex.Gate
