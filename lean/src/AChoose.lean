import AComplex

/-! Unordered pairs, each certified once. No member of the pool is
specified in advance. The count is a polynomially balanced public
witness count in the sense of Kuperberg--Samperton §1.1. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity BarrierRoundTrip
open Thread (marks allowed Public Built)
open Plain (sound price)
open Register (Gate)
open Stars (W)
open scoped Classical
noncomputable section

def ascending (s : Finset W) :=
  (ordered s).filter (fun u => pairFst u < pairSnd u)
def flipPair (u : W) := pair (pairSnd u) (pairFst u)

variable {s : Finset W} {u : W}

theorem flip_mem (m : u ∈ ordered s) : flipPair u ∈ ordered s ∧ flipPair (flipPair u)=u := by
  obtain ⟨a,b,c,t⟩ := order_mem.mp m
  simp only [flipPair,order_mem,pairFst_pair,pairSnd_pair]
  simp [a,b,c.symm,t]

theorem choose (s : Finset W) : 2*(ascending s).card=s.card*(s.card-1) := by
  let lo (u : W) := pairFst u < pairSnd u
  let hi := (ordered s).filter (fun u => ¬lo u)
  have same : (ascending s).card=hi.card := by
    apply Finset.card_bij' (fun a _ => flipPair a) (fun a _ => flipPair a)
    · intro a t
      obtain ⟨m,h⟩ := Finset.mem_filter.mp t
      exact Finset.mem_filter.mpr ⟨(flip_mem m).1,by simpa [lo,flipPair] using h.le⟩
    · intro a t
      obtain ⟨m,h⟩ := Finset.mem_filter.mp t
      have lt := lt_of_le_of_ne (le_of_not_gt h) (order_mem.mp m).2.2.1.symm
      exact Finset.mem_filter.mpr ⟨(flip_mem m).1,by simpa [flipPair] using lt⟩
    · exact fun _ h => (flip_mem (Finset.mem_filter.mp h).1).2
    · exact fun _ h => (flip_mem (Finset.mem_filter.mp h).1).2
  have e : (ascending s).card + hi.card = (ordered s).card :=
    Finset.card_filter_add_card_filter_not lo
  rw [two_mul,← order_count,e.symm,← same]

/-- A relation satisfying the counting-verifier definition of #P.
The language is not part of the input to the verifier. -/
structure Counter (S : W → Finset W) : Prop where
  test : FPPred (fun z => pairSnd z∈S (pairFst z))
  scale : ∃ p : Polynomial ℕ, ∀ x, ∀ a∈S x, a.length≤p.eval x.length

variable {d : Gate} {x y : W}

def tokens (d : Gate) (x : W) := ascending (marks x (d x))

theorem mark_test {X A : W → W} (fx : X∈FP) (fa : A∈FP) (p : Public d) :
    FPPred (fun z => A z∈marks (X z) (d (X z))) := by
  have eps := FPPred.eq (UnaryFn.length fa) (Shores.span_fp.comp fx)
  exact (eps.and (p.comp (mem_FP_pair fx fa))).of_iff fun z => by
    simp only [pairFst_pair,pairSnd_pair,marks,Finset.mem_filter,allowed]

theorem computed (p : Public d) : Counter (tokens d) := by
  have a := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have m := (mark_test pairFst_mem_FP a p).and (mark_test pairFst_mem_FP b p)
  have j := Board.eq_fp (mem_FP_pair a b) pairSnd_mem_FP
  have l := Thread.leading_fp a b
  constructor
  · apply (m.and (j.and l)).of_iff
    intro z
    simp only [tokens,ascending,Finset.mem_filter,order_mem,Function.comp_apply]
    constructor
    · rintro ⟨⟨u,v⟩,e,t⟩
      have lt := (Thread.leading_iff _ _ t.1).mp t
      exact ⟨⟨u,v,ne_of_lt lt,e⟩,lt⟩
    rintro ⟨⟨u,v,_,e⟩,t⟩
    have len := (allowed.mp (Finset.mem_filter.mp u).1).trans
      (allowed.mp (Finset.mem_filter.mp v).1).symm
    exact ⟨⟨u,v⟩,e,(Thread.leading_iff _ _ len).mpr t⟩
  · obtain ⟨q,bound⟩ := length_poly (((UnaryFn.const 3).mul Shores.span_fp).add (UnaryFn.const 2))
    refine ⟨q,fun x z t => le_trans ?_ (bound x)⟩
    obtain ⟨l,r,_,e⟩ := order_mem.mp (Finset.mem_filter.mp t).1
    have h := congrArg List.length e
    rw [pair_length,allowed.mp (Finset.mem_filter.mp l).1,
      allowed.mp (Finset.mem_filter.mp r).1] at h
    change z.length≤3*Shores.span x+2
    omega

theorem paid (b : Built x y) (s : sound x y (d x)) :
    15 + 120*(tokens d x).card = 15*(price x y (d x))^2 ∧
    ((tokens d x).card=0 ↔ price x y (d x)=1) := by
  have e := Cube.marked_count b s
  have l := choose (marks x (d x))
  have p : 0 < (marks x (d x)).card := by omega
  have mul : 2*(tokens d x).card+(marks x (d x)).card=(marks x (d x)).card^2 := by
    rw [tokens,l,Nat.mul_sub,Nat.mul_one,pow_two]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ p)
  have sq := congrArg (fun t : ℕ => t^2) e
  have total : 15 + 120*(tokens d x).card = 15*(price x y (d x))^2 := by
    change (2*(marks x (d x)).card)^2=(price x y (d x)+1)^2 at sq
    nlinarith only [sq,mul,e]
  refine ⟨total,?_⟩
  constructor
  · intro h
    rw [h,Nat.mul_zero,Nat.add_zero] at total
    nlinarith
  intro h
  rw [h,one_pow] at total;omega

end
end KnotRoundTrip.Next.Ambiguity
