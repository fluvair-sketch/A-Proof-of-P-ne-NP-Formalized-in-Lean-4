import SensitivityMap

/-! Recover the scale from the visible column alone. No advice
table, previous state or copy of the original source is read. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

variable {K L A D : Bits → ℕ} {Z : Bits → Bits}

theorem shape (g : UnaryFn K) : UnaryFn (fun x => N (K x)) := by
  have h := ((UnaryFn.const 36).mul (g.pow_const 2)).add ((UnaryFn.const 84).mul g)
  exact h.of_eq fun _ => (count _).symm
theorem coordinate (g : UnaryFn K) : UnaryFn (fun x => origin (K x)) := by
  have h := (((UnaryFn.const 36).mul (g.pow_const 2)).add
    ((UnaryFn.const 408).mul g)).add (UnaryFn.const 1)
  refine ((UnaryFn.const 6).max h).of_eq fun x => ?_
  rw [origin,Overall.Expand.start,(sizes _).2]

def index (z : Bits) :=
  ((range z.length).filter fun j => N j < Overall.N z).card
theorem found (n : ℕ) : index (page n)=n := by
  have k : ((range (page n).length).filter fun j => N j < Overall.N (page n))=range n := by
    ext i
    rw [mem_filter,mem_range,mem_range,show Overall.N (page n)=N n from rfl,length,count,count]
    by_cases e : i<n
    · have l := Nat.pow_le_pow_left e.le 2
      exact iff_of_true ⟨by nlinarith,by nlinarith⟩ e
    have l := Nat.pow_le_pow_left (le_of_not_gt e) 2
    exact iff_of_false (fun k => by nlinarith [k.2]) e
  rw [index,k,card_range]

theorem index_fp : UnaryFn index := by
  have h := FPPred.lt (shape UnaryFn.index) (Overall.size_fp.comp pairFst_mem_FP)
  refine ((UnaryFn.length id_mem_FP).count h).of_eq (fun z => ?_)
  simp only [index,id_eq,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
theorem at_data (g : UnaryFn K) (q : UnaryFn L) :
    UnaryFn (fun x => X (K x) (L x)) := (q.add (UnaryFn.const 10)).add (shape g)
theorem at_first (g : UnaryFn K) (q : UnaryFn L) :
    UnaryFn (fun x => F (K x) (L x)) := by
  refine (((coordinate g).add ((UnaryFn.const 2).mul q)).add (UnaryFn.const 4)).add
    (shape g) |>.of_eq fun x => ?_
  exact (floc _ _).symm
theorem at_last (g : UnaryFn K) (q : UnaryFn L) :
    UnaryFn (fun x => G (K x) (L x)) := by
  have h := (((coordinate g).add ((UnaryFn.const 2).mul q)).add
    (UnaryFn.const 1)).add (UnaryFn.const 4)
  exact (h.add (shape g)).of_eq fun _ => (gloc _ _).symm

theorem in_image {V : ℕ → ℕ → ℕ}
    (f : ∀ {K L : Bits → ℕ}, UnaryFn K → UnaryFn L → UnaryFn (fun x => V (K x) (L x)))
    (g : UnaryFn K) (l : UnaryFn L) (d : UnaryFn D) :
    FPPred (fun x => D x∈(range (L x)).image (V (K x))) := by
  have h := FPPred.eq (f g.lift UnaryFn.index) d.lift
  refine (FPPred.exists_lt l h).of_iff (fun x => ?_)
  simp only [mem_image,mem_range,pairFst_pair,pairSnd_pair,List.length_replicate]


end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
