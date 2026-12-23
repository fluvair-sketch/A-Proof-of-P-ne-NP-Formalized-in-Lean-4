import ApexConclusion

/-! Both mode slices in ONE formula. The bit at index N is
positive in one literal and occurs nowhere else. The rest of
the payload has the same layout as in ApexControl. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def rules : CNF :=
  [[.negVar 4,.negVar 1,.negVar 1],
   [.negVar 4,.negVar 2,.negVar 2],
   [.negVar 4,.negVar 5,.pos 7],
   [.negVar 8,.negVar 9,.pos 3],
   [.pos 0,.negVar 3,.pos 6]]
def enabled (b : Bool) (v : TotalAssignment) :=
  (v 3=true → v 0=false) ∧ (v 3=true → v 1=false) ∧
  (v 3=true → v 4=true → v 6=true) ∧
  (v 7=true → v 8=true → v 2=true) ∧ (b=false → v 2=true → v 5=true)
def safe (z : Bits) (b : Bool) (v : TotalAssignment) :=
  enabled b v ∧ CNF.evalTotal (skip 3 v)
    (Overall.Expand.core (Overall.Expand.challenge z))=true
def piece (z : Bits) : CNF :=
  rules ++ (Overall.Expand.core (Overall.Expand.challenge z)).mapVar (·+4)
def formula (z : Bits) := Overall.base z ++ (piece z).mapVar (·+Overall.N z)
def emit (z : Bits) := (formula z).encode
def data (z : Bits) (u : TotalAssignment) := skip 1 (Overall.Expand.inside z u)

theorem logic (a : TotalAssignment) :
    CNF.evalTotal a rules=true ↔ enabled (a 0) (skip 1 a) := by
  simp only [rules,enabled,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,skip,
    Lit.pos,Lit.negVar,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false,and_true]
  norm_num
  grind (splits := 30)

theorem shape (z : Bits) : (formula z).Is3CNF := by
  have t : (piece z).Is3CNF := by
    intro c k
    rcases List.mem_append.mp k with g|g
    · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at g
      rcases g with rfl|rfl|rfl|rfl|rfl <;> rfl
    exact (CNF.to3Aux_is3CNF (Overall.Expand.start (Overall.Expand.challenge z))
      (Overall.Expand.family (Overall.Expand.challenge z))).mapVar (·+4) _ g
  intro c e
  rcases List.mem_append.mp e with g|g
  · exact Overall.typed _ _ g
  exact t.mapVar _ _ g

theorem reads (z : Bits) (u : TotalAssignment) :
    CNF.evalTotal u (formula z)=true ↔ Overall.legal z u ∧ safe z (u (Overall.N z)) (data z u) := by
  rw [formula,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,Overall.rows,
    piece,Pinned.eval_append,Bool.and_eq_true,logic,TapeCuts.eval_shift]
  simp only [data,safe,Overall.Expand.inside,skip,zero_add]
  rfl

theorem fast : emit∈FP := by
  have a : (fun z => (piece z).encode)∈FP := by
    have r := Cobham.appendFn_mem_FP (constFn_mem_FP rules.encode)
      (CodeWindows.shift_fp (UnaryFn.const 4) Overall.Expand.core_fp)
    exact mem_FP_of_eq r fun z => by simp only [piece,CNF.encode_append,CodeWindows.shift_formula]
  have r := Cobham.appendFn_mem_FP Overall.base_fp (CodeWindows.shift_fp Overall.size_fp a)
  exact mem_FP_of_eq r fun z => by simp only [emit,formula,CNF.encode_append,CodeWindows.shift_formula]

def pad (b : Bool) (v : TotalAssignment) : TotalAssignment
  | 0 => b
  | i+1 => v i
def join (z : Bits) (u : TotalAssignment) (b : Bool) (v : TotalAssignment) :=
  Overall.Expand.join z u (pad b v)
theorem flag (z : Bits) (u : TotalAssignment) (b : Bool) (v : TotalAssignment) :
    join z u b v (Overall.N z)=b := by simp [join,Overall.Expand.join,pad]
theorem later (z : Bits) (u : TotalAssignment) (b : Bool) (v : TotalAssignment) :
    data z (join z u b v)=v := by rw [data,join,Overall.Expand.read_all];rfl
theorem combine (g : Overall.legal z u) (k : safe z b v) :
    CNF.evalTotal (join z u b v) (formula z)=true := by
  rw [reads,flag,later]
  exact ⟨Overall.transfer g (fun _ e => ite_eq_left e),k⟩

theorem raise (g : safe z false u) (b : Bool) : safe z b u := by
  obtain ⟨⟨p,q,r,s,t⟩,h⟩ := g
  exact ⟨⟨p,q,r,s,fun _ => t rfl⟩,h⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single
