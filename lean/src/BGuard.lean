import BTree
import RFinal

/-! Four literal guards, in order: refusal, vertex, tag, extension.
Both rails use the very same ordered tree. An empty word means the
element is the identity in the free group, not just in its abelianization. -/
namespace KnotRoundTrip.Next.Brunnian
open KnotRoundTrip.Next.Brunnian.Tree
open Complexity BarrierRoundTrip LivePairs SecondExchange
open Weave.OddCube (Corner)
open Stars (W vertex live)
open Plain (firstRoute routed)
open Thread (ports Built allowed)
open scoped Classical
noncomputable section

def right := fork leaf (fork leaf leaf)
def four := fork leaf right
theorem counts : size four=4 ∧ work four=22 := by decide +kernel

def lane (a : W) (i : Corner) (s : Bool) :=
  if s then Plain.cable a i i else Static.main a (e i) (e i)
def source (y a : W) (i : Corner) (s : Bool) (w : W) :=
  if s then routed y a i i w else firstRoute y a i w
def flags (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) : Flags
  | 0 => d a
  | 1 => decide (vertex y a)
  | 2 => decide (Cut.tag (lane a i s)=s)
  | _ => decide (Follow.Ext (pairFst y,lane a i s) w)

def link (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) :=
  emit (flags d y a i s w) four 0

def active (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) :=
  groupWord (link d y a i s w)≠1

theorem simultaneous (q : Flags) :
    lit q four 0 ↔ q 0=true ∧ q 1=true ∧ q 2=true ∧ q 3=true := by
  simp only [four,right,divide,leaf_only]
  rfl

theorem guards (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) :
    lit (flags d y a i s w) four 0 ↔ d a=true ∧ source y a i s w := by
  rw [simultaneous]
  cases s <;> simp only [flags,decide_eq_true_iff,source,lane,ite_true,ite_false,
    Bool.false_eq_true,firstRoute,routed,cell,Static.base]

theorem meaning (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) :
    (active d y a i s w ↔ d a=true ∧ source y a i s w) ∧
    (magnus 4 (link d y a i s w)=if d a=true ∧ source y a i s w then 1 else 0) ∧
    (∀ j, Universal.linking j (link d y a i s w)=0) ∧
    (link d y a i s w).length≤22 := by
  obtain ⟨t,h,k⟩ := exact (flags d y a i s w) four
  rw [guards] at t h
  refine ⟨(not_congr h.symm).trans not_not,?_,balanced _ _ _ _,(bounds _ four _).1⟩
  split
  · next e => exact t.mp e
  · next e => exact k.mpr (h.mp e)

theorem deletes {G : Type} [Group G] (p : ℕ → G) (j : ℕ) (lo : j<4) (kill : p j=1)
    (d : W → Bool) (y a : W) (i : Corner) (s : Bool) (w : W) :
    Universal.value p (link d y a i s w)=1 :=
  erased p (flags d y a i s w) four 0 j (Nat.zero_le _) lo (.inr kill)

theorem lane_fp {a : W → W} (h : a∈FP) (i : Corner) (s : Bool) :
    (fun u => lane (a u) i s)∈FP := by
  cases s
  · exact Static.entry_fp h _ _
  exact Static.entry_fp h (e i) (e (Cut.mate i))

theorem individual {x y a w : W → W} {d : Register.Gate}
    (hx : x∈FP) (hy : y∈FP) (ha : a∈FP) (hw : w∈FP)
    (hd : Thread.Public d) (i : Corner) (s : Bool) (j : ℕ) :
    FPPred (fun u => flags (d (x u)) (y u) (a u) i s (w u) j=true) := by
  have e := lane_fp ha i s
  match j with
  | 0 => exact (hd.comp (mem_FP_pair hx ha)).of_iff fun _ => by simp [flags]
  | 1 => exact (Stars.vertex_fp hy ha).of_iff fun _ => decide_eq_true_iff.symm
  | 2 =>
    have tag := Cut.tag_public.comp e
    cases s
    · exact tag.not.of_iff fun _ => by simp [flags]
    exact tag.of_iff fun _ => decide_eq_true_iff.symm
  | _+3 =>
    exact (Board.ext_fp (mem_FP_comp hy pairFst_mem_FP) e hw).of_iff fun _ => decide_eq_true_iff.symm

end
end KnotRoundTrip.Next.Brunnian
