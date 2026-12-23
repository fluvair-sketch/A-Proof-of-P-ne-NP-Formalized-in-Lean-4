import OwnCubeOriginTriple
import OwnCubeOriginKernel

/-! Sixth-power many mandatory literal tests on each sufficiently
large qualified page of an active machine. A position is a time
in an earlier rewind, independently paired with a two-dimensional
choice of physical addresses in the final rewind. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Slice (returnTimes stopAt)
variable {k t s u : ℕ} (A : TM k) (x : Qualified A) {r : Bits} {a b : Addr}
    {cf : Cfg k A.Q}

theorem Point.fields (l : Point A x s a r) (right : Point A x u b r) :
    s=u ∧ a=b := by
  obtain ⟨_,_,_,_,d⟩ := l
  obtain ⟨_,_,_,_,e⟩ := right
  have all := Trial.closure.inj (Option.some.inj (d.symm.trans e))
  exact ⟨all.1,all.2.2.1⟩

theorem Point.single (h : Point A x s a r) :
    ∃ G : RawCircuit, Slice.original A x G ∧ Fault (Shore.page A x.val) G.encode r := by
  obtain ⟨_,G,_,one,_⟩ := h
  have valid : Shore.page A x.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A _
  refine ⟨G,one.1,one.1.2,one.2.1,fun z _ => ?_⟩
  rw [Feedback.Native.demand,Shore.applies,and_iff_right valid]
  exact one.2.2 z

theorem Point.forced (h : Point A x s a r) : r∈forcedSet (Shore.page A x.val) := by
  obtain ⟨_,_,fault⟩ := Point.single A x h
  exact member.mpr (compulsory fault)

abbrev Sites (t : ℕ) := ↥(returnTimes A x (t-1)) × Index t

theorem volume (big : 3≤t) :
    t^4 ≤ 8*Fintype.card (Sites A x t) := by
  rw [Fintype.card_prod,Fintype.card_coe,slots]
  have count := Slice.many A x (t:=t-1) (by omega)
  have a : t^2≤8*(returnTimes A x (t-1)).card := by
    have hi := Nat.pow_le_pow_left (by omega : t≤2*(t-1)) 2
    rw [Nat.mul_pow] at hi
    omega
  calc
    t^4 = t^2*t^2 := by ring
    _ ≤ 8*(returnTimes A x (t-1)).card*t^2 := Nat.mul_le_mul_right _ a
    _ = _ := by ring

theorem square_to_six {K n : ℕ} (big : 3≤t) (cap : n^3≤K*t^2) :
    n^6≤8*K^2*Fintype.card (Sites A x t) := by
  calc
    n^6 = (n^3)^2 := by ring
    _ ≤ (K*t^2)^2 := Nat.pow_le_pow_left cap _
    _ = K^2*t^4 := by ring
    _ ≤ K^2*(8*Fintype.card (Sites A x t)) := Nat.mul_le_mul_left _ (volume A x big)
    _ = _ := by ring

def Matrix (t : ℕ) (row : Sites A x t → Bits) :=
  Function.Injective row ∧ ∀ v, Point A x v.1.val (cell v.2) (row v)

theorem matrix (big : 2≤t) (source : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (prep : ∀ r≤stopAt A x t, Paid A x r) :
    ∃ row : Sites A x t → Bits, Matrix A x t row := by
  choose row one using fun v : Sites A x t => independent A x big source prep v.1.property v.2
  refine ⟨row,?_,one⟩
  intro i j same
  have y := one i
  rw [same] at y
  have both := Point.fields A x y (one j)
  exact Prod.ext (Subtype.ext both.1) ((cell_injective t) both.2)

theorem Matrix.lower {row : Sites A x t → Bits} (mat : Matrix A x t row) :
    Fintype.card (Sites A x t)≤(forcedSet (Shore.page A x.val)).card := by
  have sub : Finset.univ.image row ⊆ forcedSet (Shore.page A x.val) := by
    intro z m
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp m
    exact Point.forced A x (mat.2 v)
  have n := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ mat.1,Finset.card_univ] at n

theorem wide {K n : ℕ} (pos : 0<K) (large : 5*K≤n) (bound : n^3≤K*t^2) : 3≤t := by
  by_contra! below
  have up := bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t≤2) 2))
  have down : n≤n^3 := Nat.le_self_pow (by decide) _
  omega

theorem sixth (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      ∃ (t : ℕ) (row : Sites A x t → Bits), Matrix A x t row ∧
        (length A x)^6≤K*Fintype.card (Sites A x t) ∧
        (length A x)^6≤K*(forcedSet (Shore.page A x.val)).card := by
  obtain ⟨K,N,pos,all⟩ := available A active
  refine ⟨8*K^2,max N (5*K),by positivity,fun x large => ?_⟩
  obtain ⟨t,big,cap,⟨f,source⟩,paid⟩ := all x ((max_le_iff.mp large).1)
  obtain ⟨row,mat⟩ := matrix A x big source paid
  have enough := square_to_six A x (wide pos (max_le_iff.mp large).2 cap) cap
  exact ⟨t,row,mat,enough,enough.trans (Nat.mul_le_mul_left _ (Matrix.lower A x mat))⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Point.single
#print axioms CoastlineQ.Own.Cube.OriginCut.Point.fields
#print axioms CoastlineQ.Own.Cube.OriginCut.Matrix.lower
#print axioms CoastlineQ.Own.Cube.OriginCut.sixth
