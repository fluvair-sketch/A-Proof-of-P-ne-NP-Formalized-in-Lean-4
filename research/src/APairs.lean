import AWidth

/-! A public witness for a nonzero Jones difference consists of any two
distinct marked addresses. No maximality check and no call to the
compiled second-channel oracle is part of the verifier. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built allowed)
open Plain (sound)
open Register (Gate)
open Stars (W)
open Guard (word)
open TwistWord (positive surplus)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {a : W}
def pool (d : Gate) (z : W) := positive (word z) d
def ordered (s : Finset W) := ((s ×ˢ s).filter (fun v => v.1 ≠ v.2)).image
    (fun v => pair v.1 v.2)
def double (d : Gate) (z : W) := ordered (pool d z)
def event (d : Gate) : Language := {z | 1 < (pool d z).card}

theorem order_mem {s : Finset W} {u : W} :
    u∈ordered s ↔
      pairFst u∈s ∧ pairSnd u∈s ∧ pairFst u≠pairSnd u ∧ pair (pairFst u) (pairSnd u)=u := by
  constructor
  · intro t
    obtain ⟨⟨a,b⟩,v,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨m,h⟩ := Finset.mem_filter.mp v
    rw [Finset.mem_product] at m
    simp only [pairFst_pair,pairSnd_pair];exact ⟨m.1,m.2,h,trivial⟩
  rintro ⟨p,q,h,r⟩
  exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨p,q⟩,h⟩,r⟩

theorem order_count (s : Finset W) : (ordered s).card=s.card*(s.card-1) := by
  have inj : Function.Injective (fun x : W × W => pair x.1 x.2) := by
    intro a b h
    have l := congrArg pairFst h
    have r := congrArg pairSnd h
    rw [pairFst_pair,pairFst_pair] at l
    rw [pairSnd_pair,pairSnd_pair] at r
    exact Prod.ext l r
  rw [ordered,Finset.card_image_of_injective _ inj]
  have eq : ((s ×ˢ s).filter (fun v => v.1 ≠ v.2))=s.offDiag := by
    ext x;rw [Finset.mem_filter,Finset.mem_product,Finset.mem_offDiag];tauto
  rw [eq,Finset.offDiag_card]
  rw [Nat.mul_sub,Nat.mul_one]

theorem test_double (p : Public d) :
    FPPred (fun v => pairSnd v∈double d (pairFst v)) := by
  have z := mem_FP_comp pairFst_mem_FP Guard.word_fp
  have a := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have e := Board.eq_fp (mem_FP_pair a b) pairSnd_mem_FP
  exact ((table z a p).and ((table z b p).and
    ((Board.eq_fp a b).not.and e))).of_iff (fun _ => order_mem.symm)

theorem admits (p : Public d) : Verifies (event d) (double d) := by
  have u := Shores.span_fp.comp Guard.word_fp
  refine ⟨test_double p,⟨_,((UnaryFn.const 3).mul u).add (UnaryFn.const 2),?_⟩,?_⟩
  · intro z a t
    obtain ⟨m,n,_,e⟩ := order_mem.mp t
    have l := allowed.mp (Finset.mem_filter.mp m).1
    have r := allowed.mp (Finset.mem_filter.mp n).1
    have t := congrArg List.length e
    rw [pair_length,l,r] at t
    change a.length≤3*Shores.span (word z)+2
    omega
  intro z
  rw [← Finset.card_pos,double,order_count,Nat.pos_iff_ne_zero,Ne,Nat.mul_eq_zero]
  change ¬ ((pool d z).card=0 ∨ (pool d z).card-1=0) ↔ 1 < (pool d z).card
  omega

theorem as_pair (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    let x := word z
    (pool d z).card=(surplus x (g x) d).card+1 ∧
    (double d z).card=((surplus x (g x) d).card+1)*(surplus x (g x) d).card ∧
    (z∈event d ↔ 0<(surplus x (g x) d).card) := by
  let x := word z
  have sat := (ThreeSAT.mem_language_iff_witness x).mpr ⟨[],Guard.empty z⟩
  obtain ⟨h,t,_⟩ := Thread.unique (b x)
  obtain ⟨e,n,_⟩ := TwistWord.separate (b x) (s x) sat t
  have eq : (pool d z).card=(surplus x (g x) d).card+1 :=
    by rw [pool,e,Finset.card_insert_of_notMem n]
  refine ⟨eq,?_,?_⟩
  · rw [double,order_count,eq,Nat.add_sub_cancel]
  change 1 < (pool d z).card ↔ 0 < (surplus x (g x) d).card
  rw [eq];omega

theorem detectable (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (z : W) (i : Weave.OddCube.Corner) :
    let x := word z
    (z∈event d ↔ TwistWord.gain x (g x) d i≠0) ∧
    (z∈event d ↔ Brunnian.groupWord (TwistWord.whole x (g x) d i)≠1) := by
  let x := word z
  have sat := (ThreeSAT.mem_language_iff_witness x).mpr ⟨[],Guard.empty z⟩
  obtain ⟨_,_,_,_,_,w,h⟩ := TwistWord.exact (b x) (s x) sat i
  have a := (as_pair b s z).2.2
  rw [Nat.pos_iff_ne_zero,Ne,Finset.card_eq_zero] at a
  exact ⟨a.trans (not_congr h).symm,a.trans (not_congr w).symm⟩

end
end KnotRoundTrip.Next.Ambiguity
