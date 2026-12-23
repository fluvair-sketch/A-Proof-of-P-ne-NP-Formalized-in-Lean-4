import ApexInput
import SeamTravel
import CapLoop

/-! The occupied-slot cubical down-set and the link at its
all-zero vertex. The side bit is held fixed, not a new axis.
Coordinates are tag, 8, 4, 2 and 1, in original printed order. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

open unitInterval
open scoped ContinuousMap

abbrev Point := ℝ × ℝ × ℝ × ℝ × ℝ
def support (m s : Bool) (p : Point) :=
  occupied m s (decide (p.1≠0)) (decide (p.2.1≠0)) (decide (p.2.2.1≠0))
    (decide (p.2.2.2.1≠0)) (decide (p.2.2.2.2≠0))
def positive (p : Point) := 0≤p.1 ∧ 0≤p.2.1 ∧ 0≤p.2.2.1 ∧ 0≤p.2.2.2.1 ∧ 0≤p.2.2.2.2
def unit (p : Point) := p.1≤1 ∧ p.2.1≤1 ∧ p.2.2.1≤1 ∧ p.2.2.2.1≤1 ∧ p.2.2.2.2≤1
def mass (p : Point) := p.1+p.2.1+p.2.2.1+p.2.2.2.1+p.2.2.2.2
def body (m s : Bool) : Set Point := {p | positive p ∧ unit p ∧ support m s p}
def link (m s : Bool) : Set Point := {p | positive p ∧ mass p=1 ∧ support m s p}
def wall (m s : Bool) (t h x y l : ℝ) :=
  h≠0 → x=0 ∧ y=0 ∧ (m=true → s=true → t=0 ∨ l=0)
theorem literal (m s : Bool) (t h x y l : ℝ) :
    support m s (t,h,x,y,l) ↔ wall m s t h x y l := by
  simp only [support,actual,face,decide_eq_true_eq,decide_eq_false_iff_not,not_ne_iff,wall]
  grind

variable {p : Point}
theorem sits (g : p∈link m s) : p∈body m s := by
  obtain ⟨k,q,x⟩ := g
  refine ⟨k,?_,x⟩
  obtain ⟨_,_,_,_,_⟩ := k
  unfold mass at q
  unfold unit
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def scale (c : ℝ) (p : Point) : Point :=
  (c*p.1,c*p.2.1,c*p.2.2.1,c*p.2.2.2.1,c*p.2.2.2.2)
theorem amount (p : Point) (c : ℝ) : mass (scale c p)=c*mass p := by
  unfold mass scale;dsimp only;ring
theorem inherit (g : support m s p) (c : ℝ) : support m s (scale c p) := by
  obtain ⟨t,h,x,y,l⟩ := p
  rw [literal] at g
  rw [scale,literal];dsimp only
  intro q
  have k : h≠0 := fun e => q (by rw [e,mul_zero])
  obtain ⟨a,b,d⟩ := g k
  rw [a,b,mul_zero]
  refine ⟨rfl,rfl,fun u v => ?_⟩
  rcases d u v with e|e <;> simp [e]
theorem scales (v : positive p) {c : ℝ} (k : 0≤c) : positive (scale c p) :=
  ⟨mul_nonneg k v.1,mul_nonneg k v.2.1,mul_nonneg k v.2.2.1,
    mul_nonneg k v.2.2.2.1,mul_nonneg k v.2.2.2.2⟩
theorem inside (g : p∈body m s) (c : I) : scale c.val p∈body m s := by
  have mul (x : ℝ) (e : 0≤x) (h : x≤1) : c.val*x≤1 :=
    (mul_le_of_le_one_left e c.2.2).trans h
  obtain ⟨v,k,f⟩ := g
  exact ⟨scales v c.2.1,⟨mul _ v.1 k.1,mul _ v.2.1 k.2.1,mul _ v.2.2.1 k.2.2.1,
    mul _ v.2.2.2.1 k.2.2.2.1,mul _ v.2.2.2.2 k.2.2.2.2⟩,inherit f _⟩
theorem zero (m s : Bool) : (0 : Point)∈body m s := by
  refine ⟨by simp [positive],by simp [unit],?_⟩
  exact (literal _ _ 0 0 0 0 0).mpr (by simp [wall])
theorem flat (m s : Bool) : ContractibleSpace ↥(body m s) := by
  apply Seam.contracts (a:=⟨0,zero _ _⟩)
  refine ⟨fun u => scale (1-u.1.val) u.2.val,by unfold scale;fun_prop,
    fun u => inside u.2.2 ⟨_,by constructor <;> linarith [u.1.2.1,u.1.2.2]⟩,?_,?_⟩
  · intro p;simp [scale]
  intro p;simp [scale]

end
end KnotRoundTrip.Next.Shore.Apex
