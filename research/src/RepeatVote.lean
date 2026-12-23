import SingleReset

/-! Count the first wire of each pair by unary addresses.
Neither the identity of erroneous positions nor an oracle is
an argument to the decoder. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

open Finset
def near (r : ℕ) (w y : Bits) :=
  ∃ S : Finset ℕ, 2*S.card<r ∧ ∀ i, Assignment.get w i≠Assignment.get y i → i∈S
def address (r i j t : ℕ) := i+2*(j*r+t)
def votes (r i : ℕ) (w : Bits) (j : ℕ) :=
  (range r).filter fun t => Assignment.get w (address r i j t)=false
def read (r i : ℕ) (w : Bits) (j : ℕ) := decide (r<2*(votes r i w j).card)
theorem injective (r i j : ℕ) : Function.Injective (address r i j) := by
  intro x y h;unfold address at h;omega

theorem recovers (h : near r w y) (u : ∀ t<r, Assignment.get y (address r i j t)=(!b)) :
    read r i w j=b := by
  obtain ⟨S,k,e⟩ := h
  have c (V : Finset ℕ) (l : ∀ t∈V, t<r)
      (f : ∀ t∈V, Assignment.get w (address r i j t)≠(!b)) : V.card≤S.card := by
    have sub : V.image (address r i j)⊆S := by
      intro a t
      obtain ⟨v,q,rfl⟩ := mem_image.mp t
      exact e _ (by rw [u _ (l _ q)];exact f _ q)
    exact (card_image_of_injective _ (injective r i j)).symm.trans_le (card_le_card sub)
  cases b with
  | false =>
    apply decide_eq_false
    have y := c (votes r i w j) (fun _ a => mem_range.mp (mem_filter.mp a).1)
      (fun _ a => by rw [(mem_filter.mp a).2];decide)
    omega
  | true =>
    apply decide_eq_true
    let v := fun t => Assignment.get w (address r i j t)=false
    let T := (range r).filter fun t => ¬v t
    have d : (votes r i w j).card+T.card=r :=
      (card_filter_add_card_filter_not v).trans (card_range r)
    have l := c T (fun _ k => mem_range.mp (mem_filter.mp k).1)
      (fun _ k => (mem_filter.mp k).2)
    omega

theorem vote_fp (m : UnaryFn T) (v : UnaryFn W) (f : V∈FP) (k : UnaryFn B) :
    FPPred (fun x => read (T x) (W x) (V x) (B x)=true) := by
  have addr := v.lift.add ((UnaryFn.const 2).mul ((k.lift.mul m.lift).add UnaryFn.index))
  have read := FPPred.getBit (mem_FP_comp pairFst_mem_FP f) addr
  have vote : FPPred (fun x => Assignment.get (V (pairFst x))
      (address (T (pairFst x)) (W (pairFst x)) (B (pairFst x)) (pairSnd x).length)=false) :=
    read.not.of_iff (fun _ => by simp [Assignment.get,address])
  have cnt : UnaryFn (fun x => (votes (T x) (W x) (V x) (B x)).card) := by
    refine (m.count vote).of_eq fun x => ?_
    simp only [votes,pairFst_pair,pairSnd_pair,List.length_replicate]
  exact (FPPred.lt m ((UnaryFn.const 2).mul cnt)).of_iff fun _ => decide_eq_true_iff.symm

theorem decode_fp (m : UnaryFn T) (v : UnaryFn W) (f : V∈FP) (n : UnaryFn B) :
    (fun x => Assignment.ofFn (B x) (read (T x) (W x) (V x)))∈FP := by
  have u := vote_fp m.lift v.lift (mem_FP_comp pairFst_mem_FP f) UnaryFn.index
  unfold Assignment.ofFn
  apply bitwise_mem_FP n.mem_FP u.flag_mem_FP
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  cases read (T z) (W z) (V z) i <;> rfl

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
