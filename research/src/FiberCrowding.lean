import FiberSignature

/-! At observation level two every admissible address has exponentially
many alternatives with all the same joint and native reports. This
result allows an arbitrary decoder, even one chosen for this root.
It does NOT give the decoder a private copy of the address. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Stars (W)
open Shores (span)
open scoped Classical
noncomputable section

def ConstantOn (k : ℕ) (x y : W) (d : W → Bool) := ∀ a ∈ ports x, ∀ b ∈ ports x,
  see k y a = see k y b → d a = d b

def marks (x : W) (d : W → Bool) := (ports x).filter (fun a => d a=true)

theorem many_marks {x y : W} (h : Strong x y) (d : W → Bool)
    (screen : ConstantOn 2 x y d) (keep : retained x d) :
    2^(x.length+3) ≤ (marks x d).card := by
  obtain ⟨a,p,hits⟩ := keep
  let r := x.length+3
  have len : a.length=2*r := by rw [allowed.mp p,span];unfold r;omega
  have sub : (Finset.univ.image (vary (n:=r) a)) ⊆ marks x d := by
    rintro w hw
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    have eq := agree a v len
    have valid := allowed.mpr (eq.1.symm.trans (allowed.mp p))
    have joint := same h p eq
    exact Finset.mem_filter.mpr ⟨valid,(screen _ p _ valid joint).symm.trans hits⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (inject r a),Finset.card_univ] at le
  simpa only [V,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,r] using le

theorem forced_price {x y : W} (h : Strong x y) (d : W → Bool)
    (screen : ConstantOn 2 x y d) (keep : retained x d) :
    2^(x.length+4) ≤ cost x y d + 2 := by
  obtain ⟨u,w,_⟩ := unique h.1
  have sub : marks x d ⊆ extras x y d ∪ {u,flip u} := by
    intro a mem
    obtain ⟨p,hit⟩ := Finset.mem_filter.mp mem
    by_cases bad : gap y a
    · apply Finset.mem_union_right
      simpa only [Finset.mem_insert,Finset.mem_singleton] using (endpoints h.1 w a).mp bad
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨p,hit,bad⟩)
  have count := ((many_marks h d screen keep).trans (Finset.card_le_card sub)).trans
    (Finset.card_union_le _ _)
  have two : ({u,flip u}:Finset W).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [exact_cost h.1,show x.length+4=x.length+3+1 by omega,Nat.pow_succ]
  omega

theorem no_single {x y : W} (h : Strong x y) (d : W → Bool)
    (screen : ConstantOn 2 x y d) : ¬single x d := by
  rintro ⟨a,⟨valid,hit⟩,unique⟩
  have len := allowed.mp valid
  have valid' := allowed.mpr ((len_flip a).trans len)
  have eq := screen a valid (flip a) valid' (partners_indistinguishable h valid)
  exact free (a:=a) (by rw [len,span];omega)
    (unique _ ⟨valid',eq.symm.trans hit⟩)

/-- On the same formula the geometric marks are hidden even in all the
reports together. This is a statement about level two, not all of P. -/
theorem indistinguishable {x y : W} (h : Strong x y) :
    ∃ a, Shores.hole y a ∧ Stars.live y (flip a) ∧
      see 2 y a = see 2 y (flip a) ∧
      Static.value (Static.base y) a = 1 ∧ Static.value (Static.base y) (flip a) ≠ 1 := by
  obtain ⟨a,v,_⟩ := unique h.1
  exact ⟨a,v,(partner h.1 v).2,partners_indistinguishable h (allowed.mpr ((h.1.2.1 _).mp v.1)),
    (raw_pair h.1 v).2.2.2⟩

end
end BarrierRoundTrip.Thread

#print axioms BarrierRoundTrip.Thread.many_marks
#print axioms BarrierRoundTrip.Thread.forced_price
#print axioms BarrierRoundTrip.Thread.no_single
#print axioms BarrierRoundTrip.Thread.indistinguishable
