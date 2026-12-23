import OriginCone

/-! A concrete lower bound on the number of distinct false words in a deletion certificate. This uses the project's unary parent addresses after relocation, not an additive price for precompiled snippets. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {C : RawCircuit} {D : Finset Bits} {j n b : ℕ}
variable {M : TM j} {x : Qualified M}

def size (n : ℕ) (C : RawCircuit) (k : ℕ) :=
  baseCost C + 256*n*(k+1)
theorem expense (w : P.w=2*n+3) (y : 0<n) (C : RawCircuit) (k : ℕ) :
    deletionCost P C k ≤ 2*(size n C k)^2 := by
  let u := width P.w
  let g := widthCost u (baseCost C) k
  have r : 6*u+5≤251*n := by unfold u width;omega
  have s : u+g+2≤size n C k := by
    unfold g widthCost size
    have m := Nat.mul_le_mul_right k r
    rw [Nat.mul_add (256*n) k 1, Nat.mul_one]
    have a : 251*n*k ≤ 256*n*k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have l : u≤41*n := by unfold u width;omega
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left s 2))
  change KnotRoundTrip.Next.Coast.Table.price u g ≤ 2*(u+g+2)^2
  unfold KnotRoundTrip.Next.Coast.Table.price
  nlinarith

theorem charged (w : P.w=2*n+3) (y : 0<n) (C : RawCircuit) (k : ℕ) :
    penalty n (deletionCost P C k)≤49152*(size n C k)^2 := by
  have b : n+1≤size n C k := by
    unfold size;rw [Nat.mul_add,Nat.mul_one];omega
  have h := Nat.pow_le_pow_left b 2
  have f := expense w y C k
  unfold penalty;omega

def singleton (M : TM j) (x : Qualified M) (t : ℕ) : Set Bits := {fake M x t}
def lateWords (M : TM j) (x : Qualified M) : Set Bits :=
  {u | ∃ t, Time.late M x t ∧ u=fake M x t}

theorem single_bill (lock : Lock M x t b) (cand : candidate (packet M x) C)
    (del : cuts (packet M x) (allowed C) (singleton M x t) D) :
    b<penalty (length M x) (deletionCost (packet M x) C D.card) := by
  obtain ⟨G,c,f,v⟩ := print cand del
  refine lt_of_not_ge fun h => ?_
  have cap : penalty (length M x) G.encode.length ≤ b := by unfold penalty at *;omega
  exact Bool.false_ne_true ((v _ (Set.mem_singleton _) (dim M x t)).symm.trans (lock.pair G c cap))

theorem locked_bound (lock : Lock M x t b) (y : 0<length M x) (cand : candidate (packet M x) C)
    (del : cuts (packet M x) (allowed C) (singleton M x t) D) :
    b<49152*(size (length M x) C D.card)^2 :=
  (single_bill lock cand del).trans_le (charged (Size.clock M x) y _ _)

theorem sum_bound (M : TM j) (norm : Reset.marked M) :
    ∃ N, ∀ x : Qualified M, N≤length M x → ∀ (C : RawCircuit) (D : Finset Bits),
      candidate (packet M x) C →
      cuts (packet M x) (allowed C) (lateWords M x) D →
      Size.width (length M x) < 32*(2*(size (length M x) C D.card)+1) := by
  obtain ⟨N,q⟩ := Time.together_late M norm
  refine ⟨max N 1,fun x l C D a d => ?_⟩
  obtain ⟨g,k⟩ := max_le_iff.mp l
  obtain ⟨G,u,p,h⟩ := print a d
  let v := size (length M x) C D.card
  have e : G.encode.length≤2*v^2 := p.trans (expense (Size.clock M x) k _ _)
  have w : Nat.sqrt (2*G.encode.length) ≤ 2*v := by
    have d := Nat.sqrt_le (2*G.encode.length)
    nlinarith
  by_contra! no
  have f : Time.small M x ({()} : Finset Unit) (fun _ => G) :=
    ⟨fun _ _ => u,by simp only [Finset.sum_singleton,tally];exact
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right w 1)).trans no⟩
  obtain ⟨t,b,_,pass⟩ := q x g Unit _ _ f
  exact Bool.false_ne_true ((h _ (show fake M x t∈lateWords M x from ⟨t,b,rfl⟩)
    (dim M x t)).symm.trans (pass () (by simp)))

end
end CoastlineQ.Own.Origin
