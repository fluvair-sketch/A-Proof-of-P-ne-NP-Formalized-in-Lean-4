import JProduct

/-! One explicit finite link union for each choice of input, program
and rail. Every witness word up to the official bound is included,
even on a wholly empty rail. There is no YES oracle for selection.
The union can be exponentially large. -/
namespace KnotRoundTrip.Next.Jones.Laurent.Union
open Brunnian
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built ports Public)
open Plain (sound price)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

def witnesses (y : W) := keySet ((pairFst y).length+1) (fun _ => True)
def labels (x y : W) := ports x ×ˢ witnesses y
def flagsAt (y : W) (d : W → Bool) (i : Corner) (s : Bool) (u : W × W) :=
  flags d y u.1 i s u.2
def fixed (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :=
  (labels x y).filter (fun u => lit (flagsAt y d i s u) four 0)
def mark (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :=
  loss (labels x y) (flagsAt y d i s)
def c8 (x y : W) (d : W → Bool) (i : Corner) (s : Bool) : ℤ :=
  (-32:ℤ)^((labels x y).card-1)*(-48*((fixed x y d i s).card:ℤ))

variable {x y a w : W} {d : W → Bool} {i : Corner} {s : Bool}
theorem width (q : source y a i s w) : w∈witnesses y := by
  rw [witnesses,mem_keySet]
  refine ⟨?_,True.intro⟩
  cases s
  · exact SAT.ThreeSAT.witness_length_le _ _ q.2.2.1
  exact SAT.ThreeSAT.witness_length_le _ _ q.2.2.1

theorem occurs :
    (a,w)∈fixed x y d i s ↔ a∈ports x ∧ active d y a i s w := by
  rw [fixed,labels,Finset.mem_filter,Finset.mem_product,flagsAt,guards,(meaning _ _ _ _ _ _).1]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,width h.2.2⟩,h.2⟩⟩

theorem addresses (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :
    (fixed x y d i s).image Prod.fst=detected x y d i s := by
  ext a
  rw [Finset.mem_image,detected,Finset.mem_filter]
  constructor
  · rintro ⟨⟨u,w⟩,h,rfl⟩
    exact ⟨(occurs.mp h).1,w,(occurs.mp h).2⟩
  rintro ⟨m,w,g⟩
  exact ⟨(a,w),occurs.mpr ⟨m,g⟩,rfl⟩

theorem leading (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :
    Coefficient (mark x y d i s) (c8 x y d i s) := by
  have e := product (labels x y) (flagsAt y d i s)
  have total : (∑ u∈labels x y, cash (flagsAt y d i s u))=
      -48*((fixed x y d i s).card:ℤ) := by
    let f := flagsAt y d i s
    have eq (u : W × W) : cash (f u)=if lit (f u) four 0 then (-48:ℤ) else 0 := by
      have key := Brunnian.exact (f u) four
      by_cases h : lit (f u) four 0
      · have v : magnus 4 (emit (f u) four 0)=1 := key.1.mp h
        rw [cash,v,mul_one,calibrated,ite_eq_left h]
      have z : magnus 4 (emit (f u) four 0)=0 := key.2.2.mpr (key.2.1.mp h)
      rw [cash,z,mul_zero,ite_eq_right h]
    rw [Finset.sum_congr rfl (fun u _ => eq u),←Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_comm]
    rfl
  rw [total] at e
  exact e

theorem reset (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :
    mark x y d i s=0 ↔ flat x y d i s := by
  constructor
  · intro z a mem w
    by_contra ne
    have hit : (a,w)∈fixed x y d i s := occurs.mpr ⟨mem,ne⟩
    have pos := Finset.card_pos.mpr (show (fixed x y d i s).Nonempty from ⟨_,hit⟩)
    have non : c8 x y d i s≠0 := mul_ne_zero (pow_ne_zero _ (by decide)) (mul_ne_zero
      (by decide) (by exact_mod_cast pos.ne'))
    exact nonzero (leading x y d i s) non z
  intro empty
  have same : tensor (labels x y) (flagsAt y d i s)=∏ _u∈labels x y, base := by
    apply Finset.prod_congr rfl
    rintro ⟨a,w⟩ h
    have p := (Finset.mem_product.mp h).1
    have eq := (Laurent.exact (flags d y a i s w)).1.mpr (empty a p w)
    change base+difference (flags d y a i s w)=base
    rw [eq,add_zero]
  rw [mark,loss,same,Finset.prod_const,sub_self]

theorem threshold (b : Built x y) (good : sound x y d) (i : Corner) :
    mark x y d i false≠0 ∧ (mark x y d i true≠0 ↔ 3≤price x y d) := by
  rw [Ne,Ne,reset,reset]
  refine ⟨(actual_left b good i).1,?_⟩
  rw [← on_right i b good]
  constructor
  · intro fail
    by_contra empty
    exact fail fun a ha w => Classical.byContradiction fun ne => empty ⟨a,ha,w,ne⟩
  rintro ⟨a,ha,w,q⟩ all
  exact q (all a ha w)

theorem final {g : W → W} (fp : g∈FP) (b : ∀ x, Built x (g x)) (i : Corner) :
    (Complexity.P=Complexity.NP ↔ ∃ d, Public d ∧ ∀ x, sound x (g x) (d x) ∧
      mark x (g x) (d x) i true=0 ∧ mark x (g x) (d x) i false≠0) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔
       ∀ d, Public d → (∀ x, sound x (g x) (d x)) → ∃ x, mark x (g x) (d x) i true≠0) := by
  simp only [Ne,reset]
  exact ⟨(criterion fp b i).2.2,(criterion fp b i).1⟩

end
end KnotRoundTrip.Next.Jones.Laurent.Union
