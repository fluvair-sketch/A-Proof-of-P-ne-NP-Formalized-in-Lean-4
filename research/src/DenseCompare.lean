import DenseChoice

/-! A common middle instance, with decision YES on every input.
A difference in any one of k·2^k independent bits is equivalent
to a disconnected real fiber in the focused second expansion. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

variable {k : ℕ}
def neg (v : Table k) : Table k := fun p i => !(v p i)
def gapCount (k : ℕ) := 2^k * k^2
def taut : Clause := [Lit.pos 0,Lit.negVar 0]
def gap (k : ℕ) : CNF := List.replicate (gapCount k) taut
def center (k : ℕ) := gap k ++ fence k
def formula (u v : Table k) := half u ++ (center k ++ half (neg v))
def raw (u v : Table k) := (formula u v).encode
def input (u v : Table k) := NameSwap.panel (raw u v)

theorem gap_ok (k : ℕ) (a : TotalAssignment) : CNF.evalTotal a (gap k)=true := by
  rw [CNF.evalTotal,List.all_eq_true]
  intro c h
  have t := (List.mem_replicate.mp h).2
  rw [t];simp [taut,Clause.evalTotal]

theorem eval (a : TotalAssignment) (u v : Table k) :
    CNF.evalTotal a (formula u v)=true ↔ select a (u (addr k a)) ∧
      exclusive k a ∧ select a (neg v (addr k a)) := by
  simp only [formula,center,Pinned.eval_append,Bool.and_eq_true,gap_ok,true_and,
    test_fence,test_half]

def pick (p : Vec k) (r : Wire k) : TotalAssignment :=
  fun i => if h : i<k then p ⟨i,h⟩ else decide (i=atWire r)
theorem picked (p : Vec k) (r : Wire k) :
    addr k (pick p r)=p ∧ ∀ j : Wire k, pick p r (atWire j)=true ↔ j=r := by
  refine ⟨?_,fun j => ?_⟩
  · funext i;rw [addr,pick,dite_eq_left i.isLt]
  simp [pick,not_lt_of_ge (bounds j).1,different.eq_iff]

theorem unequal (u v : Table k) : raw u v∈SAT.language ↔ u≠v := by
  have eq : raw u v∈SAT.language ↔ (formula u v).Satisfiable := by
    refine ⟨?_,fun t => ⟨_,rfl,t⟩⟩
    rintro ⟨φ,c,h⟩
    have w : formula u v=φ := CNF.encode_injective c
    exact w.symm ▸ h
  rw [eq,CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨a,h⟩ rfl
    obtain ⟨⟨i,b,t⟩,one,⟨j,c,f⟩⟩ := (eval a u u).mp h
    obtain ⟨e,d⟩ := Prod.mk.inj (one _ _ t f)
    subst j
    have z := (Prod.mk.inj d).1
    simp [neg] at z
  intro ne
  obtain ⟨p,r⟩ := Function.ne_iff.mp ne
  obtain ⟨i,t⟩ := Function.ne_iff.mp r
  let w : Wire k := (i,u p i,false)
  have eq' : neg v p i=u p i := by
    unfold neg;cases h : u p i <;> cases e : v p i <;> simp_all
  obtain ⟨h,a⟩ := picked p w
  refine ⟨pick p w,(eval _ _ _).mpr ?_⟩
  rw [h]
  refine ⟨⟨i,false,(a _).mpr rfl⟩,fun x y b c => ((a x).mp b).trans ((a y).mp c).symm,
    ⟨i,false,(a _).mpr ?_⟩⟩
  rw [eq']

theorem meaning (s : Bool) (u v : Table k) :
    Elevator.Middle.asks (input u v) ∧
    ThreeSAT.Witness (Spot.emit s (input u v)) [] ∧
    (input u v∈Spot.problem s ↔ u≠v) ∧
    (Spot.exceptional s (input u v) 0 ↔ u≠v) := by
  refine ⟨NameSwap.panel_yes _,(Spot.positive _ _).2,(Spot.active _ _).trans (unequal u v),?_⟩
  rw [input,Spot.identified,Spot.panel_on,unequal,and_iff_right rfl]

end
end KnotRoundTrip.Next.Dense
