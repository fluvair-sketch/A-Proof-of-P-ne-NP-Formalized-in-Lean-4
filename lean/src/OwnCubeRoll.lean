import OwnCubeTurn

/-! The aggregate is obtained by comparing actual eight-check
readings with the same positive reference. The indexing convention
is fixed before the ring: use the first column as the moving test.
A full traversal yields exactly one unit of parity there, with a
literal witnessing edge, for every consistent relabeling. -/
namespace CoastlineQ.Own.Cube.Orient
open KnotRoundTrip.Next Feedback.Native
open Weave.OddCube Weave.Cauchy
open FinalWeave.Cube FinalWeave.Kernel
open scoped Classical
noncomputable section

variable {p : W} {a d : W → W} {S : List W}
  (u : Feedback.Native.Ring (Shore.width p) a d) (g : Fin (Shore.width p) → Bool)
  (held : Corner → W)

def collect : ℕ → Panel
  | 0 => basis
  | t+1 =>
    if h : t<u.n then
      overlay (collect t) (overlay basis (panel u g ⟨t,h⟩ held true))
    else collect t

theorem unchanged (B A : Panel) : overlay B (overlay A A)=B := by
  funext i j
  exact (by decide : ∀ x y : Bool, bitXor x (bitXor y y)=x) _ _

theorem delta (B A G : Panel) : overlay B (overlay A (overlay A G)) = overlay B G := by
  funext i j
  exact (by decide : ∀ x y z : Bool, bitXor x (bitXor y (bitXor y z))=bitXor x z) _ _ _

theorem compiled (good : Strong p S a d) (known : ∀ j, held j∈S) (t : ℕ) (h : t≤u.n) :
    collect u g held t=trace basis (fun _ => (origin,origin)) (signAt u g) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have l : t<u.n := h
    rw [collect,dite_eq_left l,ih (Nat.le_of_lt l),trace,native_bit u g _ held good known]
    change _ = if signAt u g t=signAt u g (t+1) then _ else _
    by_cases eq : signAt u g t=signAt u g (t+1)
    · rw [ite_eq_left eq,ite_eq_right (show ¬fault u g (⟨t,l⟩ : Fin u.n) from not_not.mpr eq),unchanged]
    rw [ite_eq_right eq,ite_eq_left (show fault u g (⟨t,l⟩ : Fin u.n) from eq),delta]

theorem residue (good : Strong p S a d) (known : ∀ j, held j∈S) :
    collect u g held u.n = overlay basis (pulse (origin,origin)) ∧
    SecondExchange.total K15Code.f (collect u g held u.n)≠1 ∧
    ∃ i : Fin u.n,
      collect u g held u.n=panel u g i held true ∧
      SecondExchange.total K15Code.f (panel u g i held false)=1 ∧
      code u g i true≠code u g i false := by
  have h := compiled u g held good known u.n le_rfl
  have bad : SecondExchange.total K15Code.f (collect u g held u.n)≠1 := by
    rw [h]
    exact detects u clean _ _
  have flip : collect u g held u.n = overlay basis (pulse (origin,origin)) := by
    rw [h,Fold.single_trace,opposite]
    cases signAt u g 0 <;> rfl
  obtain ⟨i,no,yes,different⟩ := lost u g held good known
  have defect : fault u g i := Classical.byContradiction fun stay =>
    no ((read u g i held good known).1.mpr stay)
  refine ⟨flip,bad,i,?_,yes,different⟩
  rw [flip,native_bit u g i held good known,ite_eq_left defect]

end
end CoastlineQ.Own.Cube.Orient
#print axioms CoastlineQ.Own.Cube.Orient.compiled
#print axioms CoastlineQ.Own.Cube.Orient.residue
