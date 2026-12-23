import GResidual

/-! Remove only refusals strictly below a verified, uniformly named
candidate. No evaluation of the top address is needed. This operation
is safe even away from the image of the guard reduction. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built allowed candidate best leading)
open Plain (sound)
open Register (Gate origin)
open Stars (W)
open Guard (start word)
open TwistWord (positive surplus)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {x y a h : W}

def trim (d : Gate) : Gate := fun x a =>
  d x a && !(decide (candidate x (start x) ∧ leading a (start x)))

theorem fast (p : Public d) : Public (trim d) := by
  have u := mem_FP_comp pairFst_mem_FP Guard.start_fp
  have r := (Thread.candidate_fp pairFst_mem_FP u).and (Thread.leading_fp pairSnd_mem_FP u)
  exact (p.and r.not).of_iff (fun z => by simp [trim]; tauto)

theorem safe (b : Built x y) (s : sound x y (d x)) : sound x y (trim d x) := by
  intro a m t
  by_cases q : d x a=false
  · exact s a m q
  have on' := Bool.eq_true_of_not_eq_false q
  have l : candidate x (start x) ∧ leading a (start x) := by
    simpa [trim,on'] using t
  have e := (Thread.leading_iff _ _ l.2.1).mp l.2
  by_contra no
  have j : Shores.hole y a := ⟨(b.2.1 a).mpr (allowed.mp m),no⟩
  exact (not_lt_of_ge (((Thread.missing b a).mp j).2 _ l.1)) e

theorem same (d : Gate) (x : W) : trim d x (start x)=d x (start x) := by
  have l : ¬leading (start x) (start x) :=
    mt (Thread.leading_iff _ _ rfl).mp (lt_irrefl _)
  simp [trim,l]

theorem only_less (d : Gate) (x y : W) : surplus x y (trim d) ⊆ surplus x y d := by
  intro a m
  obtain ⟨v,t⟩ := Finset.mem_filter.mp m
  obtain ⟨u,n,q,f⟩ := Finset.mem_filter.mp v
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨u,n,q,(Bool.and_eq_true_iff.mp f).1⟩,t⟩

def upper (d : Gate) (x : W) := (positive x d).filter (fun a => start x<a)
def misses (d : Gate) (z : W) := d (word z) (start (word z))=true
def excess (d : Gate) (z : W) := (positive (word z) (trim d)).card-1

theorem upper_mem : a∈upper d x ↔
    (a≠origin x ∧ Sign.normal x a ∧ d x a=true) ∧ start x<a := by
  rw [upper,positive,Finset.mem_filter,Finset.mem_filter]
  exact and_congr_left' ⟨And.right,fun h => ⟨allowed.mpr h.2.1.1.1,h⟩⟩

theorem clean_mem (z : W) (a : W) :
    a∈positive (word z) (trim d) ↔
    (a=start (word z) ∧ misses d z) ∨ a∈upper d (word z) := by
  let x := word z
  have k : candidate x (start x) := (Guard.preset z).1
  constructor
  · intro m
    obtain ⟨u,n,v,f⟩ := Finset.mem_filter.mp m
    have f' := (Bool.and_eq_true_iff.mp f).1
    rcases lt_trichotomy a (start x) with l|e|r
    · have rule := (Thread.leading_iff _ _ ((allowed.mp u).trans k.1.symm)).mpr l
      have eq : trim d x a=false := by rw [trim,decide_eq_true ⟨k,rule⟩];simp
      exact (Bool.false_ne_true (eq.symm.trans f)).elim
    · rw [e] at f'
      exact .inl ⟨e,f'⟩
    · exact .inr (upper_mem.mpr ⟨⟨n,v,f'⟩,r⟩)
  rintro (⟨rfl,t⟩|m)
  · exact Finset.mem_filter.mpr ⟨allowed.mpr k.1,Guard.distinct _,(Guard.preset z).2.1,
      (same d x).trans t⟩
  obtain ⟨⟨n,v,f⟩,l⟩ := upper_mem.mp m
  have e : ¬leading a (start x) := mt (Thread.leading_iff _ _ (v.1.1.trans k.1.symm)).mp
    (not_lt_of_ge l.le)
  have h : trim d x a=true := by simp [trim,e,show d x a=true from f]
  exact Finset.mem_filter.mpr ⟨allowed.mpr v.1.1,n,v,h⟩

theorem count (d : Gate) (z : W) :
    (positive (word z) (trim d)).card =
      (upper d (word z)).card + if misses d z then 1 else 0 := by
  have o : start (word z)∉upper d (word z) := fun t => lt_irrefl _ (upper_mem.mp t).2
  by_cases t : misses d z
  · have e : positive (word z) (trim d) = insert (start (word z)) (upper d (word z)) := by
      ext a;rw [clean_mem,Finset.mem_insert,and_iff_left t]
    rw [e,Finset.card_insert_of_notMem o,ite_eq_left t]
  have e : positive (word z) (trim d) = upper d (word z) := by
    ext a;simp [clean_mem,t]
  rw [e,ite_eq_right t,Nat.add_zero]

theorem culprit (b : Built x y) (s : sound x y (d x)) (t : best x h)
    (v : h≠origin x) : h∈positive x d :=
  Finset.mem_filter.mpr ⟨allowed.mpr t.1.1,v,Sign.normalized t,
    Plain.says_no b ((Thread.missing b h).mpr t) _ s⟩

theorem exact (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    let x := word z
    excess d z = (surplus x (g x) (trim d)).card ∧
    excess d z ≤ (surplus x (g x) d).card ∧
    (excess d z:ℤ) = -TwistWord.index x (trim d) ∧
    (upper d x).card = excess d z + if misses d z then 0 else 1 := by
  let x := word z
  have sat := (ThreeSAT.mem_language_iff_witness x).mpr ⟨[],Guard.empty z⟩
  have t := safe (b x) (s x)
  have e := (TwistWord.exact (b x) t sat Weave.OddCube.origin).1
  have a := TwistWord.oriented (b x) (trim d)
  rw [Plain.unit (b x)] at a
  have m := Finset.card_le_card (only_less d x (g x))
  have u := count d z
  change (positive x (trim d)).card=(upper d x).card + _ at u
  change (positive x (trim d)).card-1 = _ ∧
    (positive x (trim d)).card-1 ≤ _ ∧ (((positive x (trim d)).card-1:ℕ):ℤ) = _ ∧
    (upper d x).card=(positive x (trim d)).card-1 + _
  dsimp only [x] at e a u m ⊢
  by_cases t' : misses d z <;> simp only [t',ite_true,ite_false] at u ⊢ <;> omega

end
end KnotRoundTrip.Next.Ambiguity
