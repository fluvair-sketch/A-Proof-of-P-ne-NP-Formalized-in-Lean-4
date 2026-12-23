import ThirdWide

/-! Compare two complete level-two K15 row wires. At each slot, a
change of row flips exactly the same subset of positions 0,2,6.
The rest of the paired word cancels, for every choice of address. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip FixedTests SecondExchange
open Weave.OddCube (Corner origin add bitXor)
open PNP.TriangleSimulation
open VerifierLift.Binary (Bit double)
open scoped Classical
noncomputable section
def dif (x y : Bits) := List.zipWith (fun a b => a != b) x y

theorem dif_append {x y : Bits} (e : x.length=y.length) (u v : Bits) :
    dif (x++u) (y++v)=dif x y++dif u v := List.zipWith_append e

theorem dif_same (x : Bits) : dif x x=List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (b != b)::dif x x=_ 
    rw [ih,List.length_cons,List.replicate_succ]
    cases b <;> rfl

theorem dif_double {x y : Bits} (e : x.length=y.length) :
    dif (doubleBits x) (doubleBits y)=doubleBits (dif x y) := by
  induction x generalizing y with
  | nil =>
    have p : y=[] := List.length_eq_zero_iff.mp e.symm
    subst y;rfl
  | cons b x ih =>
    cases y with
    | nil => simp at e
    | cons c y =>
      change (b != c)::(b != c)::dif (doubleBits x) (doubleBits y)=
        (b != c)::(b != c)::doubleBits (dif x y)
      rw [ih (Nat.succ.inj e)]

def marks (z : Corner) : Bits := [z.1,false,z.2.1,false,false,false,z.2.2,false]
def band (z : Corner) (m : ℕ) :=
  doubleBits (marks z++List.replicate m false) ++ [false,false]
def bands (z : Corner) (m n : ℕ) := (List.replicate n (band z m)).flatten
def shiftRow (i j : Circuit.I) := add (e.symm i) (e.symm j)

theorem band_length (z : Corner) (m : ℕ) : (band z m).length=2*(8+m)+2 := by
  simp only [band,doubleBits_length,List.length_append,List.length_replicate,
    show (marks z).length=8 by rfl];rfl

theorem bands_length (z : Corner) (m n : ℕ) : (bands z m n).length=(2*(8+m)+2)*n := by
  induction n with
  | zero => simp [bands]
  | succ n ih =>
    rw [bands,List.replicate_succ,List.flatten_cons,List.length_append,band_length,←bands,ih,
      Nat.mul_succ,Nat.add_comm]

theorem boolean (b c d : Bool) : ((! (bitXor b d)) != (! (bitXor c d))) = (bitXor b c) := by
  cases b <;> cases c <;> cases d <;> rfl

theorem marks_rule (u v w : Corner) :
    dif (PanelFormula.candidate (add u w)) (PanelFormula.candidate (add v w))=marks (add u v) := by
  simp only [PanelFormula.candidate,add,dif,List.zipWith_cons_cons,List.zipWith_nil_left,
    marks,boolean];rfl

theorem slot (a : Bits) (i j k : Circuit.I) :
    dif (delimit (Static.main a i k)) (delimit (Static.main a j k)) =
    band (shiftRow i j) a.length := by
  have l : (Static.main a i k).length=(Static.main a j k).length :=
    (Static.row_length Static.first a i k).trans (Static.row_length Static.first a j k).symm
  change dif (doubleBits (Static.main a i k)++[false,true])
    (doubleBits (Static.main a j k)++[false,true]) = _
  rw [dif_append (by rw [doubleBits_length,doubleBits_length];exact congrArg (2*·) l),dif_double l]
  unfold Static.main Static.rows Pinned.make
  rw [dif_append ((PanelFormula.length_candidate _).trans
     (PanelFormula.length_candidate _).symm),marks_rule,dif_same]
  rfl

theorem group (a : Bits) (i j : Circuit.I) {n : ℕ} (p : Fin n → Circuit.I) :
    dif (code n (fun k => Static.main a i (p k))) (code n (fun k => Static.main a j (p k))) =
      bands (shiftRow i j) a.length n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := (Static.row_length Static.first a i (p 0)).trans
      (Static.row_length Static.first a j (p 0)).symm
    rw [code,code,pair,pair,dif_append (by rw [delimit_length,delimit_length];exact congrArg (fun t => 2*t+2) l),
      slot,ih (fun k => p k.succ),bands,bands,List.replicate_succ,List.flatten_cons]

theorem packed_rows (x a : Bits) (i j : Circuit.I) :
    dif (wire x (Static.main a i)) (wire x (Static.main a j)) =
      List.replicate (delimit x).length false ++ bands (shiftRow i j) a.length 8 := by
  have l := (Static.row_length Static.first a i none).trans (Static.row_length Static.first a j none).symm
  simp only [wire,pair]
  rw [dif_append rfl,dif_same,
    dif_append (by rw [delimit_length,delimit_length];exact congrArg (fun t => 2*t+2) l),slot,group a i j (fun k : Fin 7 => some k)]
  rfl

def atOffset (x : Bits) (j : ℤ) : Bit :=
  if 0≤j ∧ x[j.toNat]?=some true then 1 else 0

theorem symbol_delta {x y : Bits} (l : x.length=y.length) (s : Fin 5 → Bit) (i : ℤ) :
    PNP.TriangleSimulation.initial s x i + PNP.TriangleSimulation.initial s y i = (s 0+s 1)*atOffset (dif x y) (i-1) := by
  cases i with
  | negSucc i => simp [PNP.TriangleSimulation.initial,symbolAt,double,atOffset]
  | ofNat i => cases i with
  | zero => simp [PNP.TriangleSimulation.initial,symbolAt,double,atOffset]
  | succ i =>
    have e : (Int.ofNat (i+1))-1=(i:ℤ) := by change (i:ℤ)+1-1=i;omega
    simp only [PNP.TriangleSimulation.initial,symbolAt,e,atOffset,Int.natCast_nonneg,Int.toNat_natCast,true_and,
      dif,List.getElem?_zipWith]
    by_cases h : i<x.length
    · rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem (h.trans_eq l)]
      cases x[i] <;> cases y[i] <;> simp [double,add_comm]
    · rw [List.getElem?_eq_none (le_of_not_gt h),List.getElem?_eq_none (by omega)]
      simp [double]

theorem trim (n : ℕ) (x : Bits) (i : ℤ) :
    atOffset (List.replicate n false++x) i=atOffset x (i-n) := by
  unfold atOffset
  by_cases a : 0 ≤ i
  · by_cases b : (n:ℤ) ≤ i
    · rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
         List.length_replicate,show i.toNat-n=(i-n).toNat by omega]
      simp [a,b]
    · rw [List.getElem?_append_left (by rw [List.length_replicate];omega),
         List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate]
      simp [b]
  · simp [a,show ¬(n:ℤ) ≤ i by omega]

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.packed_rows
#print axioms Elevator.Third.Wide.symbol_delta
