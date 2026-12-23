import StaticReach

/-! Cut before the existential projection. Left vertices are equal-length
addresses. Right vertices are actual 3-SAT witnesses. Each right vertex
has at most one neighbour, since the prefix specifies the address.
No board, kernel, orientation, or return edge enters the decision problem. -/
namespace BarrierRoundTrip.Stars
open Complexity LivePairs FixedTests
open Pinned (switch)
open PanelFormula (candidate)
open TapeCuts (possible)
open scoped Classical
noncomputable section
abbrev W := List Bool

def vertex (y a : W) := pair (pairFst y) (List.replicate a.length true) = y
def stem (a : W) := candidate switch ++ a
def edge (y a w : W) := vertex y a ∧ Follow.Ext (pairFst y,stem a) w
def live (y a : W) := ∃ w, edge y a w
def isolated : Language := {y | ∃ a, vertex y a ∧ ¬live y a}

theorem bound {y a : W} (h : vertex y a) : a.length ≤ y.length := by
  have e := congrArg List.length h
  rw [pair_length,List.length_replicate] at e;omega

theorem address_length {y a : W} (h : vertex y a) : (pairSnd y).length = a.length := by
  have eq := congrArg pairSnd h
  rw [pairSnd_pair] at eq
  rw [← eq,List.length_replicate]

/-- Any two-step walk from a left vertex to a left vertex immediately
returns to its starting address. This also rules out all simple cycles. -/
theorem star {y a b w : W} (ha : edge y a w) (hb : edge y b w) : a=b := by
  have same : a.length=b.length := (address_length ha.1).symm.trans (address_length hb.1)
  have e : (stem a).length = (stem b).length := by
    simp only [stem,List.length_append,same]
  have first := List.prefix_iff_eq_take.mp ha.2.2
  have second := List.prefix_iff_eq_take.mp hb.2.2
  change stem a = w.take (stem a).length at first
  change stem b = w.take (stem b).length at second
  rw [e,← second] at first
  exact List.append_cancel_left first

/-- Explicit projection from a right vertex to its only possible owner. -/
def owner (y w : W) := (w.drop 8).take (pairSnd y).length
theorem owned {y a w : W} (h : edge y a w) : owner y w = a := by
  rw [owner,address_length h.1]
  obtain ⟨t,ht⟩ := h.2.2
  change (candidate switch ++ a) ++ t = w at ht
  rw [← ht,List.append_assoc,← PanelFormula.length_candidate switch,List.drop_left,List.take_left]

theorem owner_fp :
    (fun z => owner (pairFst z) (pairSnd z)) ∈ FP :=
  take_mem_FP (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 8))
    (UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP))

theorem vertex_fp {y a : W → W} (hy : y ∈ FP) (ha : a ∈ FP) :
    FPPred (fun z => vertex (y z) (a z)) :=
  Board.eq_fp (mem_FP_pair (mem_FP_comp hy pairFst_mem_FP) (UnaryFn.length ha).mem_FP) hy

theorem extension_fp {y a w : W → W} (hy : y ∈ FP) (ha : a ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => Follow.Ext (pairFst (y z),stem (a z)) (w z)) :=
  Board.ext_fp (mem_FP_comp hy pairFst_mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) ha) hw

def check : Language := {t | let y := pairFst (pairFst t)
                             let a := pairSnd (pairFst t)
                             vertex y a ∧ ¬Follow.Ext (pairFst y,stem a) (pairSnd t)}

theorem check_P : check ∈ P := by
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact FPPred.mem_P ((vertex_fp y a).and (extension_fp y a pairSnd_mem_FP).not)

theorem shape : isolated =
    polyExistsLang Polynomial.X (polyForallLang (Polynomial.X+1) check) := by
  ext y
  simp only [isolated,Set.mem_ofPred_eq,mem_polyExistsLang,mem_polyForallLang,
    Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_one,check,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨a,h,no⟩
    exact ⟨a,bound h,fun w _ => ⟨h,fun e => no ⟨w,h,e⟩⟩⟩
  · rintro ⟨a,_,all⟩
    refine ⟨a,(all [] (Nat.zero_le _)).1,?_⟩
    rintro ⟨w,_,h⟩
    have le : w.length ≤ (pairFst y).length+1 := SAT.ThreeSAT.witness_length_le _ _ h.1
    have := pairFst_length_le y
    exact (all w (by rw [pair_length];omega)).2 h

theorem fixed_length (φ : SAT.CNF) (m : ℕ) (a : W) :
    vertex (Static.pack φ m) a ↔ a.length=m := by
  rw [vertex,Static.pack,pairFst_pair]
  constructor
  · intro eq
    simpa only [List.length_replicate] using congrArg List.length (pair_inj eq).2
  · rintro rfl;rfl

theorem support (φ : SAT.CNF) (m : ℕ) (small : m ≤ φ.encode.length)
    (a : W) (len : a.length=m) : live (Static.pack φ m) a ↔ possible φ a := by
  subst m
  have h := (fixed_length φ a.length a).mpr rfl
  have raw : live (Static.pack φ a.length) a ↔
      PNP.PrefixLanguage.Live (Static.formula φ a.length).encode (candidate switch ++ a) := by
    simp only [live,edge,h,true_and]
    simp only [Static.pack,pairFst_pair,stem]
    rfl
  rw [raw,Static.live_main φ a small switch,or_iff_right (by decide : switch ≠ Weave.OddCube.origin),
    and_iff_right rfl]

theorem packed (φ : SAT.CNF) (m : ℕ) (small : m ≤ φ.encode.length) :
    Static.pack φ m ∈ isolated ↔ Static.wins φ m := by
  simp only [isolated,Set.mem_ofPred_eq,fixed_length,Static.wins]
  exact exists_congr fun a => and_congr_right fun len => not_congr (support φ m small a len)

theorem complete : Static.Complete isolated := by
  refine ⟨by rw [shape];exact sigma_two _ _ check_P,fun T h => ?_⟩
  obtain ⟨m,φ,hm,hφ,size,ok⟩ := AddressNormal.construct T h
  refine ⟨_,Static.pack_fp hφ hm,fun x => ?_⟩
  exact (ok x).trans (packed (φ x) _ (size x).2.2).symm

end
end BarrierRoundTrip.Stars
#print axioms BarrierRoundTrip.Stars.star
#print axioms BarrierRoundTrip.Stars.owned
#print axioms BarrierRoundTrip.Stars.owner_fp
#print axioms BarrierRoundTrip.Stars.support
#print axioms BarrierRoundTrip.Stars.complete
