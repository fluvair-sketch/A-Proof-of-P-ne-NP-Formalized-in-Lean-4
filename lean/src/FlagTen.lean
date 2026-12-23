import FlagAnswers

/-! Read all ten real high words at the new native width. Include
their original positive records and count on both compiled sides.
The same middle gate is used before choosing a presentation. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open Finset
open Shores (span payload)
open Thread (Built candidate best Public)
open Spot.Ordered (sample reply)
open Register (Gate)

def name (z : W) (i : ℕ) := Shape.encode (span (emit false z)) (sample z i)
def seats (z : W) := (range 10).image (name z)
def gate : Gate := fun z a => decide (a∈seats z)
def observe (z : W) := Center.atCenter gate z

theorem named (i : ℕ) : (fun z => name z i)∈FP :=
  Carrier.address_fp (emit_fp false) (Spot.Ordered.wires_fp i)
theorem readable_gate : Public gate := by
  have h (S : Finset ℕ) :
      FPPred (fun z => pairSnd z∈S.image (name (pairFst z))) := by
    induction S using Finset.induction_on with
    | empty => exact (FPPred.const False).of_iff fun _ => by simp
    | insert i s _ ih =>
      have e := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (named i))
      exact (e.or ih).of_iff fun _ => by simp
  exact (h (range 10)).of_iff fun _ => decide_eq_true_iff.symm

theorem number (z : W) : (seats z).card=10 := by
  have u : Function.Injective (name z) := by
    intro i j e
    have f := congrArg payload e
    rw [name,name,Shape.decoded,Shape.decoded] at f
    exact Spot.Ordered.inject z f
  rw [seats,card_image_of_injective _ u,card_range]

theorem zero_name (w : W) : select (board w)=name (board w) 0 := by
  rw [select,ite_eq_left (entry w)];rfl

theorem maximum_at (w : W) (d : Bool) :
    best (emit d (board w)) (name (board w) 0) := by rw [←zero_name];exact selected _ _

theorem member (h : 8≤w.length) (d : Bool) {u : W} (m : u∈seats (board w)) :
    candidate (emit d (board w)) u := by
  obtain ⟨i,f,rfl⟩ := mem_image.mp m
  have l := mem_range.mp f
  have t : ThreeSAT.Witness (emit d (board w)) (sample (board w) i) := by
    rw [source];exact tickets _ _ (by omega)
  rw [name,span,←length d]
  exact Shape.accepted t

variable {g c : W → W}
def counted (c : W → W) (d : Bool) (z : W) :=
  let x := emit d z
  let D := observe z
  Reverse.Counts D x (c x) 19 ∧
  (∀ a, Reverse.missing D x a ↔ a=name z 0) ∧
  (∀ i < 10, ThreeSAT.Witness x (sample z i) ∧ ¬∃ t,Spot.k15 (sample z i) t) ∧
  (∀ a, solve (pair z a)=reply Spot.Ordered.crown (pair x a))

theorem ten (b : ∀ x, Built x (g x)) (p : ∀ x, Positive.compiled x (c x))
    (long : 8≤w.length) (d : Bool) : counted c d (board w) := by
  let z := board w
  let x := emit d z
  let D := observe z
  have m : best x (name z 0) := maximum_at _ _
  have v : Plain.sound x (g x) (D x) := by
    intro a q t
    apply ((b _).2.2 _ (((b _).2.1 _).mpr (Thread.allowed.mp q))).mpr
    intro f
    have j := (Thread.max_unique _).unique m f
    exact (of_decide_eq_false t) (mem_image.mpr ⟨0,mem_range.mpr (by decide),j⟩)
  have r : Reverse.firstSet D x=seats z := by
    ext a
    rw [Reverse.first_mem,Reverse.selected]
    change decide (a∈seats z)=true ∧ candidate x a ↔ _
    rw [decide_eq_true_iff]
    exact and_iff_left_of_imp (member long _)
  have size := congrArg card r
  rw [number] at size
  obtain ⟨l,_,s,_⟩ := Reverse.original (b x) v
  have price : Plain.price x (g x) (Reverse.norm D x)=19 := by omega
  refine ⟨Reverse.count_at (p x) (b x) v price,fun a =>
    (Reverse.obligatory (b x) v).trans ⟨fun t => (Thread.max_unique _).unique t m,
      fun f => f.symm ▸ m⟩,fun i e => ?_,same d w⟩
  rw [source]
  refine ⟨tickets _ _ (by omega),?_⟩
  rw [Spot.copy_ok,Spot.Ordered.high_all];decide

end
end KnotRoundTrip.Next.Flags
