import SpotTensor

/-! Same task, same unlabelled gate and same actual named addresses.
The switch copy is in the second position, leaving the first bit pinned
to false. Both printed boards therefore share the same maximum. -/
namespace KnotRoundTrip.Next.Spot.Ten
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle
open Thread (candidate best Built Public)
open Shores (span payload)
open Register (Gate)
open NameSwap (panel)
open scoped Classical
noncomputable section

def idAt (z : W) (i : ℕ) := Shape.encode (span (text z)) (List.replicate i false)
def names (z : W) := (range 10).image (idAt z)
def table : Gate := fun z a => decide (a∈names z)
def common (z : W) := Center.atCenter table z
def listed (z : W) := names z ×ˢ (univ : Finset Bool)

theorem number (z : W) : (names z).card=10 := by
  have h : Function.Injective (idAt z) := by
    intro i j p
    have t := congrArg (fun w => (payload w).length) p
    simpa only [idAt,Shape.decoded,List.length_replicate] using t
  rw [names,card_image_of_injective _ h,card_range]

theorem quick : Public table := by
  have r : FPPred (fun z => ∃ i<10, idAt (pairFst z) i=pairSnd z) := by
    refine Inside.limited (UnaryFn.const 10) ?_
    have z := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have h := Carrier.address_fp (mem_FP_comp z simple_fp) (UnaryFn.index.replicate_mem_FP false)
    have t := Board.eq_fp h (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    exact t
  exact r.of_iff fun u => by
    simp only [table,decide_eq_true_iff,names,mem_image,mem_range]

def pairOf (z x : W) := x=emit false z ∨ x=text z
theorem width {z x : W} (p : pairOf z x) : x.length=(text z).length := by
  rcases p with rfl|rfl;exact unchanged _ _;rfl

theorem good {w x : W} (p : pairOf (panel w) x) :
    ThreeSAT.Witness x [] ∧ ¬Guard.first x := by
  have blank := (positive false w).2
  rcases p with rfl|rfl
  · refine ⟨blank,?_⟩
    rintro ⟨v,t,q⟩
    have a := ((Inside.Channel.truth (shape _ _) _).mp t).2
    have b := (semantics false (panel w) (Assignment.get v)).mp a
    have c : Assignment.get v 0=false := ((NameSwap.evaluated _ _ _ _).mp b.1).1.1
    exact Bool.false_ne_true (c.symm.trans q)
  refine ⟨(same_answer false (panel w) []).mpr blank,?_⟩
  rintro ⟨v,t,q⟩
  have a := ((Inside.Channel.truth (typed _) _).mp t).2
  rw [←CNF.evalTotal_get_internal,plain,Pinned.eval_append,Bool.and_eq_true,front] at a
  exact Bool.false_ne_true (a.1.1.symm.trans q)

theorem fits {w x : W} (p : pairOf (panel w) x) :
    best x (idAt (panel w) 0) ∧ ∀ a∈names (panel w), candidate x a := by
  have h := width p
  have same : span (text (panel w))=span x := by rw [span,span,h]
  obtain ⟨b,u⟩ := good p
  constructor
  · rw [idAt,same]
    exact ⟨Shape.accepted b, fun _ v => Guard.lower u v⟩
  intro a m
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  obtain ⟨φ,e,_,v⟩ := b.1
  have l : 60≤x.length := by
    obtain ⟨_,d,_,t⟩ := replacement false (panel w)
    rw [h,d,List.length_append,t];omega
  rw [idAt,same]
  apply Shape.accepted
  refine ⟨⟨_,e,?_,?_⟩,b.2⟩
  · have k := mem_range.mp r
    rw [List.length_replicate];omega
  simpa only [List.nil_append] using (CNF.eval_append_replicate_false [] i φ).trans v

theorem safe {w x y : W} (p : pairOf (panel w) x) (b : Built x y) :
    Plain.sound x y (table (panel w)) := by
  intro a q e
  apply (b.2.2 a ((b.2.1 _).mpr (Thread.allowed.mp q))).mpr
  intro top
  have t := (Thread.max_unique _).unique top (fits p).1
  exact (of_decide_eq_false e) (mem_image.mpr ⟨0,mem_range.mpr (by decide),t.symm⟩)

theorem addresses {w x : W} (p : pairOf (panel w) x) :
    Reverse.firstSet (common (panel w)) x=names (panel w) := by
  ext a
  rw [Reverse.first_mem,Reverse.selected,common,Center.atCenter,table,decide_eq_true_iff]
  exact and_iff_left_of_imp ((fits p).2 a)

end
end KnotRoundTrip.Next.Spot.Ten
