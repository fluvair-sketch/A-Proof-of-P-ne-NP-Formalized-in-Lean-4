import OwnCubeOriginReach

/-! Use a single rewind of a single genuine execution. The
upper half of its chosen locations is visited first. Pair each
of those positions with every position in the lower half. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Slice
variable {k t : ℕ} (A : TM k) (x : Qualified A)
    {cf : Cfg k A.Q}

abbrev Index (t : ℕ) := Fin t × Fin t
def cell (a : Index t) := slot a.1.val (t+a.2.val)

theorem cell_injective (t : ℕ) : Function.Injective (cell (t:=t)) := by
  intro a b eq
  have first := congrFun eq 0
  have second := congrFun eq 1
  simp only [cell,slot,Tickets.two,ite_true,show (1 : Fin 2)≠0 from by decide,
    ite_false,Writable.work.injEq] at first second
  exact Prod.ext (Fin.ext first) (Fin.ext (Nat.add_left_cancel second))

theorem slots (t : ℕ) : Fintype.card (Index t)=t^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,pow_two]

theorem square (large : 2≤t) (source : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (prep : ∀ r≤stopAt A x t, Paid A x r) (a : Index t) :
    ∃ G, Class A x (cell a) G := by
  let i := a.1.val
  let j := t+a.2.val
  have lt : i<j := by unfold i j;omega
  have limit : j≤3*(k+1)*(t-1) := by
    have l : 3≤3*(k+1) := by omega
    have high := Nat.mul_le_mul_right (t-1) l
    unfold j
    omega
  obtain ⟨y,pathY,_,_,headY,_⟩ := return_frame A x source (by omega : 0<t-1)
    (by omega) j limit
  obtain ⟨f,pathF,_,_,headF,_⟩ := return_frame A x source (by omega : 0<t-1)
    (by omega) i (lt.le.trans limit)
  have order : atTime A x (t-1) j < atTime A x (t-1) i := by
    unfold atTime SweepReal.offset
    omega
  have endAt := (bounds A x (t-1) i).2
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at endAt
  exact two_visits A x (prep _ endAt.le) order pathY pathF headY headF lt.ne

theorem grid (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
      ∃ (t : ℕ) (code : Index t → RawCircuit), 2≤t ∧ (length A x)^3≤K*t^2 ∧
        (∀ a, Class A x (cell a) (code a)) := by
  obtain ⟨K,N,pos,net⟩ := available A active
  refine ⟨K,N,pos,fun x wide => ?_⟩
  obtain ⟨t,big,cap,⟨f,path⟩,paid⟩ := net x wide
  choose code fits using square A x big path paid
  exact ⟨t,code,big,cap,fits⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.cell_injective
#print axioms CoastlineQ.Own.Cube.OriginCut.square
#print axioms CoastlineQ.Own.Cube.OriginCut.grid
