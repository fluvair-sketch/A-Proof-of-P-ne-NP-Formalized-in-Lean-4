import UTestScan
import UProgram

/-! Closed, unpinned count for any finite list of reversible gates.
No property of a hypothetical correct algorithm occurs in this file. -/
namespace KnotRoundTrip.Next.Universal.Tally
open KnotRoundTrip.Next.Universal.Small (Test Shade Tuple)
open scoped Classical
noncomputable section
variable {I : Type}

def first (i j : Fin 5) : Word (Name I) := comm [key i] [key j]
def cube (i j k : Fin 5) : Word (Name I) :=
  comm [key i] [key j,key k,key j,key k,key j,key k]
def initial : Fin 12 → Word (Name I)
  | 0 => first 0 2 | 1 => first 0 3 | 2 => first 0 4
  | 3 => first 1 3 | 4 => first 1 4 | 5 => first 2 4
  | 6 => cube 0 1 2 | 7 => cube 2 1 0 | 8 => cube 1 2 3
  | 9 => cube 3 2 1 | 10 => cube 2 3 4 | 11 => cube 4 3 2

def words (idx : I → Fin 5) : Test I → Word (Name I)
  | .inl i => initial i
  | .inr (i,j) => comm [(.inr i,true),key (idx i)] [(j,true)]

theorem balanced (idx : I → Fin 5) (j : Test I) (k : Name I) :
    linking k (words idx j)=0 := by
  rcases j with i|⟨i,j⟩
  · fin_cases i <;> exact zero _ _ _
  exact zero _ _ _

theorem effect (idx : I → Fin 5) (x : Tuple I) (j : Test I) :
    value (fun i => Small.flux (x i)) (words idx j)=Small.result idx x j := by
  rcases j with i|⟨i,j⟩
  · fin_cases i <;> simp only [words,initial,first,cube,action,Small.result,Small.probe,
      Small.instruction,Small.commutator] <;>
      simp [value,factor,key,Small.data,pow_succ,mul_assoc]
  rw [words,action]
  simp [value,factor,key,Small.data,Small.result,Small.probe,Small.commutator]

structure Layout (I : Type) [Fintype I] where
  route : Strand.Route (Wire.Pin I)
  through : Tester.Routes (Wire.Pin I) (Test (Wire.Body I))
  order : List (Test (Wire.Body I))
  unique : order.Nodup
  complete : ∀ j, j∈order

variable [Fintype I] (d : Layout I) (w : List (Net.Gate I)) (s : Net.State I)

def diagram := Tester.all d.through (words (Wire.slot s)) (Wire.system d.route w) d.order
def closes : Small.Seam (Wire.Body I) :=
  Tester.closed d.through (words (Wire.slot s)) (Wire.system d.route w) d.order
def colors := Small.countAll (closes d w s)

theorem test_motion : Small.testsCorrect (Wire.slot s) (closes d w s)
    (fun x => Strand.run (Wire.system d.route w) x=x) := by
  intro x z h
  rw [closes,Tester.trace_eq _ _ _ _ d.unique d.complete _ _ h]
  simp_rw [effect]

theorem return_count : (colors d w s : Small.F)=
    if Net.run w s=s then 6 else 1 := by
  have b := Small.signal (Wire.width I).2.2 (test_motion d w s)
    (Wire.fixed d.route w) (Net.run w s=s) (Wire.orbit d.route w s)
  by_cases h : Net.run w s=s <;> simpa only [h,ite_true,ite_false,colors] using b

end
end KnotRoundTrip.Next.Universal.Tally
