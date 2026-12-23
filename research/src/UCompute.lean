import ULayer
import Mathlib.Tactic.Ring

/-! A reversible triangle with explicit work return. The incoming bit
is arbitrary. At each level the old row is read-only. The fresh support
is reset by the inverse block after copying the top into the answer. -/
namespace KnotRoundTrip.Next.Universal
open PNP.TriangleSimulation
namespace Machine
open Layer
variable {n m : ℕ}

def copy (row : Tile m 1) (z : Bool) :=
  if h : 1<m then z ^^ (row (0,⟨1,h⟩) && row (0,⟨1,h⟩)) else z

theorem terminal (w : Row (Fin m) 1) (z : Bool) :
    copy (paint w) z=(z ^^ decide ((w 0).val=1)) := by
  by_cases h : 1<m
  · have a : (w 0=⟨1,h⟩) ↔ (w 0).val=1 := Fin.ext_iff
    simp [copy,h,paint,a]
  · have e : (w 0).val≠1 := by omega
    simp [copy,h,e]

def run (op : Fin m → Fin m → Fin m) :
    (n : ℕ) → Tile m (1+n) → Bool → Bool × Bool
  | 0,row,z => (copy row z,true)
  | n+1,row,z =>
    let L := program m (1+n)
    let t := Layer.run op row L (blank _ _)
    let v := run op n t z
    let back := Layer.run op row L.reverse t
    (v.1,v.2 && decide (∀ i j, back (i,j)=false))

theorem uncompute (op : Fin m → Fin m → Fin m) (n : ℕ) (s : Tile m (1+n)) (z : Bool) :
    (run op n s z).2=true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,restore,ih,blank]

theorem sim (op : Fin m → Fin m → Fin m) (n : ℕ) (w : Row (Fin m) (1+n)) (z : Bool) :
    (run op n (paint w) z).1=(z ^^ decide ((shrink op 1 n w 0).val=1)) := by
  induction n with
  | zero => exact terminal _ _
  | succ n ih =>
    exact (congrArg (fun s => (run op n s z).1)
      (computes (n:=1+n) op w)).trans (ih (merge op w))

def eval (c : Probe) (w : PNP.TriangleSimulation.Word) (z : Bool) :=
  let r := radius c.degree w
  run c.table.op (2*r)
    (paint (window (1+2*r) (initial c.table.seed w) (-(r:ℤ)))) z

theorem correct (c : Probe) (w : PNP.TriangleSimulation.Word) (z : Bool) :
    eval c w z=(z ^^ decide (c.answer w=1),true) :=
  Prod.ext (sim _ _ _ _) (uncompute _ _ _ _)

def operations (m : ℕ) : ℕ → ℕ
  | 0 => if 1<m then 1 else 0
  | n+1 => 2*(program m (1+n)).length+operations m n

theorem work (m n : ℕ) :
    operations m n=n*(n+1)*(m*m)+(if 1<m then 1 else 0) := by
  induction n with
  | zero => simp [operations]
  | succ n ih =>
    rw [operations,volume,ih]
    ring

def wires (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => (1+(n+1))*m+wires m n
theorem width (m n : ℕ) : 2*wires m n=(n+1)*(n+2)*m := by
  induction n with
  | zero => rw [wires]
  | succ n ih => rw [wires,mul_add,ih];ring

theorem scales (c : Probe) (w : PNP.TriangleSimulation.Word) :
    let m := c.size
    let r := radius c.degree w
    operations m (2*r)=(2*r)*(2*r+1)*(m*m)+(if 1<m then 1 else 0) ∧
    5+2*(wires m (2*r)+1)=7+2*(2*r+1)*(r+1)*m := by
  dsimp only
  refine ⟨work _ _,?_⟩
  rw [mul_add,width];ring

end Machine
end KnotRoundTrip.Next.Universal
