import SpotRadius

/-! A single comparison on each input. The ten measured addresses
are fixed pointwise even by the middle-coordinate permutation used on
the original kernel. The only initial assumption on w is its truth. -/
namespace KnotRoundTrip.Next.Spot.Ten
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle
open NameSwap (panel)
open Positive.Lap (RunsOn ledger)
open Chambers.Geo (Space cube)
open scoped Classical
noncomputable section

theorem stays (s : Bool) (z : W) (i : ℕ) : permute s (idAt z i)=idAt z i := by
  have h : turn s (List.replicate i false)=List.replicate i false := by
    rcases i with _|_|_|i
    · rfl
    · rfl
    · rfl
    rw [List.replicate_succ,List.replicate_succ,List.replicate_succ]
    cases s <;> rfl
  let a := idAt z i
  have t : pairFst (a.drop 1)=List.replicate i false := Shape.decoded _ _
  have u : alter s (a.drop 1)=a.drop 1 := by
    rw [alter,t,h,←t];exact (factor _).1
  change a.take 1 ++ alter s (a.drop 1)=a
  rw [u,List.take_append_drop]

theorem probes (s : Bool) (z : W) (a : W) (h : a∈names z) :
    Basis.act s (Shores.span (emit s z)) (Positive.Lap.ticket (emit s z) a)=
      Positive.Lap.ticket (text z) a ∨
    a.length≠Shores.span (emit s z) := by
  by_cases e : a.length=Shores.span (emit s z)
  · left
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [Basis.tickets s (unchanged _ _) e,stays]
  exact .inr e

def sameMatrices (z : W) :=
  ∀ a : Weave.Anchored.Rows, Weave.Anchored.Accepts a →
  ∀ i j : PNP.Replay.Slot (3*Shores.span (emit false z)),
    let p := (ledger Positive.self (emit false z)).run
    let q := (ledger Positive.self (text z)).run
    let l := Basis.rewire false z i
    let r := Basis.rewire false z j
    (PNP.KernelTensor.matrix a (Shores.span (emit false z))+p.F-p.Zhat) i j=
      (PNP.KernelTensor.matrix a (Shores.span (text z))+q.F-q.Zhat) l r ∧
    (p.Zhat-p.F) i j=(q.Zhat-q.F) l r

theorem matrices (z : W) : sameMatrices z := by
  have k (x : W) : x∉Positive.Lap.solved Positive.self :=
    mt (Positive.self_test _ _).mp (Positive.Lap.outside x)
  exact fun _ t => Basis.same_tensor t (iff_of_false (k _) (k _))

theorem comparison :
    Thread.Public table ∧ Basis.compute false∈FP ∧
    ∃ g∈FP, ∃ c∈FP, ∃ f, RunsOn domain f ∧
    (∀ x, Thread.Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ w∈SAT.language, let z := panel w
      let x := emit false z
      let y := text z
      (∀ d s, material z x (c x) d s=material z y (c y) d s) ∧
      (∀ a∈names z, Basis.act false (Shores.span x) (Positive.Lap.ticket x a)=
        Positive.Lap.ticket y a) ∧
      (∀ t, pairOf z t → Thread.best t (idAt z 0) ∧ observedAt f t (idAt z 0) ∧
        Reverse.Counts (common z) t (c t) 19 ∧ Plain.price t (g t) (table z)=19) ∧
      charges f x=charges f y ∧ charges Positive.self x=charges Positive.self y ∧
      sameMatrices z ∧ (∃! p, exceptional false z p) ∧
      ¬IsConnected (fiber false z 0) ∧ IsPathConnected (flat z 0) ∧
      (¬∃ F, extendsCode false z F) := by
  obtain ⟨q,g,h,c,v,f,r,b,t,info⟩ := contrast
  refine ⟨q,Basis.efficient _,g,h,c,v,f,r,b,t,fun w yes => ?_⟩
  let z := panel w
  obtain ⟨m,u,e,k,p⟩ := info w
  have y := (panel_on w).mpr yes
  have exactAt (a) (d : a∈names z) := (fits (w:=w) (x:=emit false z) (.inl rfl)).2 a d
  refine ⟨m,fun a d => (probes false z a d).resolve_right
    (fun bad => bad (exactAt a d).1),u,e,matched _ _,matrices _,p.mpr yes,?_,
    k _ (panel_base _),no_extension false y⟩
  exact ((identified false _ _).mpr ⟨rfl,y⟩).2

end
end KnotRoundTrip.Next.Spot.Ten
