import PickUniform
import StretchChange

/-! One total selector with correct width on ALL candidates,
before the model, budget, witness family and program are chosen.
Only the packet and actual candidate are visible at run time. -/
namespace KnotRoundTrip.Next.Shore.Strategy
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety
open Coast (Good Miss)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {R : Bits → Bits} {p c : Bits} {k a b n j pad : ℕ} {D : TM k}

def total (R : Bits → Bits) :=
  (∀ p c, (R (pair p c)).length=width p) ∧
  ∀ p∈dom, ∀ c, rawTest p c (R (pair p c))=[true] ↔
    ∀ r : Bits, r.length=width p → rawTest p c r=[true]
def normalize (R : Bits → Bits) (z : Bits) :=
  if (R z).length=width (pairFst z) then R z else List.replicate (width (pairFst z)) false
theorem regular (r : R∈FP) : normalize R∈FP := by
  have w : UnaryFn (fun z => width (pairFst z)) :=
    (uniformCompactRowLength_unary 2).comp pairFst_mem_FP
  exact (FPPred.eq (UnaryFn.length r) w).ite_mem_FP r (w.replicate_mem_FP false)
theorem length (R : Bits → Bits) (p c : Bits) :
    (normalize R (pair p c)).length=width p := by
  rw [normalize,pairFst_pair];split
  · assumption
  exact List.length_replicate
theorem body_iff (v : p∈dom) :
    Good body width p c ↔ ∀ r : Bits, r.length=width p → rawTest p c r=[true] :=
  ⟨fun h r l => ((applies _ _ _).mp (h _ l)).2,
    fun h r l => (applies _ _ _).mpr ⟨v,h _ l⟩⟩
theorem ready (h : Coast.uniformRow dom body width R) : total (normalize R) := by
  refine ⟨length R,fun p v c => ⟨?_,fun u => u _ (length _ _ _)⟩⟩
  intro ok
  rw [←body_iff v]
  by_contra bad
  obtain ⟨l,k⟩ := (h p v c).mp bad
  rw [normalize,pairFst_pair,ite_eq_left l] at ok
  exact k ((applies _ _ _).mpr ⟨v,ok⟩)
theorem strong (h : total R) : Coast.uniformRow dom body width R := by
  intro p v c
  rw [body_iff v,←h.2 p v c,Miss,and_iff_right (h.1 p c),applies,and_iff_right v]

theorem equivalent : (∃ R∈FP, total R) ↔ P = NP := by
  rw [←Pick.full]
  exact ⟨fun ⟨_,g,h⟩ => ⟨_,g,strong h⟩,fun ⟨_,g,h⟩ => ⟨_,regular g,ready h⟩⟩
theorem families (h : total R) (v : p∈dom) (F : Bits → Prop) :
    (∃ c, F c ∧ rawTest p c (R (pair p c))=[true]) ↔
    ∃ c, F c ∧ ∀ r : Bits, r.length=width p → rawTest p c r=[true] :=
  exists_congr fun _ => and_congr_right fun _ => h.2 p v _
theorem succeeds (h : total R) (v : p∈dom) (b : ℕ) :
    (∃ c : Bits, c.length≤p.length^b ∧ rawTest p c (R (pair p c))=[true]) ↔ p∈series b := by
  rw [families h v (fun c : Bits => c.length≤p.length^b),admitted,and_iff_right v]
  exact exists_congr fun _ => and_congr_right fun _ => (body_iff v).symm
theorem proper (r : R∈FP) (h : total R) (p : Bits) :
    (fun c => R (pair p c))∈FP ∧
      ∀ n, CoastlineQ.Exchange.Proper n (width p) (fun c => R (pair p c)) := by
  have v := mem_FP_comp (mem_FP_pair (constFn_mem_FP p) id_mem_FP) r
  exact ⟨v,fun _ c _ => h.1 p c⟩

end
end KnotRoundTrip.Next.Shore.Strategy
