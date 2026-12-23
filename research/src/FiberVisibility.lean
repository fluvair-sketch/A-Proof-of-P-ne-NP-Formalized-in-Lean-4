import FiberCrowding

/-! The same compiler as in the low-level obstruction. Now allow the
level to be any fixed integer, chosen once for every input size.
No public decoder gets the address as extra data. -/
namespace BarrierRoundTrip.Thread
open Complexity LivePairs SecondExchange FixedTests
open PNP.TriangleSimulation (signature signature_refines)
open Stars (W)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

def Absorbed {Y : Type} (f : W → Y) :=
  ∃ k, ∀ x z, signature k x = signature k z → f x=f z

theorem together {Y Z : Type} {f : W → Y} {g : W → Z}
    (h : Absorbed f) (p : Absorbed g) : Absorbed (fun z => (f z,g z)) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,p⟩ := p
  obtain ⟨s,sk⟩ := signature_refines (le_max_left k l)
  obtain ⟨t,tl⟩ := signature_refines (le_max_right k l)
  refine ⟨max k l,fun x z e => Prod.ext (h _ _ ?_) (p _ _ ?_)⟩
  · exact (sk _).symm.trans ((congrArg s e).trans (sk _))
  · exact (tl _).symm.trans ((congrArg t e).trans (tl _))

theorem collect {Y J : Type} [Fintype J] {f : W → J → Y}
    (h : ∀ i, Absorbed (fun z => f z i)) : Absorbed f := by
  choose k all using h
  let m := Finset.univ.sup k
  refine ⟨m,fun x z e => ?_⟩
  funext i
  obtain ⟨s,drop⟩ := signature_refines
    (show k i ≤ m from Finset.le_sup (f:=k) (Finset.mem_univ i))
  exact all i x z ((drop _).symm.trans ((congrArg s e).trans (drop _)))

theorem row_fp (c : Corner → W) {y a : W → W} (hy : y ∈ FP) (ha : a ∈ FP) (i : I) :
    (fun z => wire (packed (Static.base (y z))) (Static.rows c (a z) i)) ∈ FP := by
  have orig := mem_FP_pair (mem_FP_comp hy pairFst_mem_FP) (constFn_mem_FP [])
  have slot (j : I) : (fun z => Static.rows c (a z) i j) ∈ FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP _) ha
  exact mem_FP_pair orig (mem_FP_pair (slot none)
    (code_fp (fun z j => Static.rows c (a z) i (some j)) (fun j => slot (some j))))

theorem sees (k : ℕ) (c : Corner → W) {y a : W → W} (hy : y ∈ FP) (ha : a ∈ FP) :
    Absorbed (fun z => record k (y z) (Static.rows c (a z))) := by
  have joint : Absorbed (fun z i =>
      obs k (packed (Static.base (y z))) (Static.rows c (a z) i)) :=
    collect (fun i => FixedTests.modulus (row_fp c hy ha i) k)
  have col (i j : I) : Absorbed (fun z =>
      view k (cell (Static.base (y z)) (Static.rows c (a z)) i j)) := by
    have slot : (fun z => Static.rows c (a z) i j) ∈ FP :=
      Cobham.appendFn_mem_FP (constFn_mem_FP _) ha
    exact FixedTests.modulus (mem_FP_pair (mem_FP_comp hy pairFst_mem_FP) slot) k
  have all : Absorbed (fun z i j =>
      view k (cell (Static.base (y z)) (Static.rows c (a z)) i j)) :=
    collect (fun i => collect (col i))
  exact together joint all

abbrev Summary := Report × Report
def reports (k : ℕ) (y a : W) : Summary := (see k y a).2

theorem readable (k : ℕ) (D : Summary → Bool) {y a : W → W} (hy : y ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => D (reports k (y z) (a z))=true) := by
  have know : Absorbed (fun z => reports k (y z) (a z)) :=
    together (sees k PanelFormula.candidate hy ha) (sees k Pinned.alternate hy ha)
  obtain ⟨l,cap⟩ := know
  let Q := fun t => ∃ z, D (reports k (y z) (a z)) = true ∧ signature l z = t
  apply (FixedTests.read l Q).of_iff
  intro z
  constructor
  · rintro ⟨u,hit,eq⟩
    exact (congrArg D (cap u z eq)).symm.trans hit
  · exact fun hit => ⟨z,hit,rfl⟩

def load (t : W) : W :=
  let x := pairFst (pairFst t)
  let a := (pairFst (pairSnd t)).drop 8
  pair (pair x (List.replicate a.length true)) a

theorem load_fp : load ∈ FP := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := drop_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP) (UnaryFn.const 8)
  exact mem_FP_pair (mem_FP_pair x (UnaryFn.length a).mem_FP) a

theorem restore {y a : W} (ok : Stars.vertex y a) :
    load (wire (packed (Static.base y)) (Static.main a none)) = pair y a := by
  have drop : (Static.main a none none).drop 8 = a := by
    change (PanelFormula.candidate (Weave.OddCube.add (e.symm none) (e.symm none)) ++ a).drop 8 = _
    rw [← PanelFormula.length_candidate (Weave.OddCube.add (e.symm none) (e.symm none)),
      List.drop_left]
  simp only [load,wire,packed,Static.base,pairFst_pair,pairSnd_pair,drop]
  rw [ok]

theorem exact_if (eq : P=NP) :
    ∃ (k : ℕ) (D : Summary → Bool), ∀ y a, Stars.vertex y a →
      D (reports k y a) = marked y a := by
  have h := (middle_iff.mpr eq).comp load_fp
  have known : {z | opened (load z)=true} ∈ P := FPPred.mem_P h
  obtain ⟨k,d,read⟩ := (FixedTests.test_iff _).mp known
  refine ⟨k,fun r => d (r.1.1 none),fun y a valid => ?_⟩
  let t := wire (packed (Static.base y)) (Static.main a none)
  change d (signature k t) = _
  rw [read]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Set.mem_ofPred_eq,t,restore valid,middle_eq]

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.readable
#print axioms BarrierRoundTrip.Thread.exact_if
