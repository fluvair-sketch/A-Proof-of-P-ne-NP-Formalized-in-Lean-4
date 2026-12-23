import OwnCubeOriginPairs
import OwnBareVerify
import FeedbackControl

/-! Fixed negative controls for the native pairing experiments.
The chosen source scans and answers ONE, even on the negative packets
below.  It provides long enough physical prefixes, but no correctness
or uniform selection assumption. -/
namespace FinalWeave.ShoreFoil
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ.Own CoastlineQ.Own.Cube
open KnotRoundTrip.Next
open Feedback.Native (demand)
open scoped Classical
noncomputable section

local notation "srcM" => Feedback.Native.Example.source

/-- Each distinct rewind time contributes its own singleton fault. -/
theorem mandatory {j t l : ℕ} {A : TM j} {Q : (machine A).toTM.Q → Prop}
    (s : Bare.Star A l Q t) :
    (Bare.returnTimes A l t).card ≤ (forcedSet (Shore.page A l)).card := by
  obtain ⟨B,_,_,all⟩ := s
  let D := Bare.returnTimes A l t
  have pick (i : ↥D) : ∃ r, r ∈ forcedSet (Shore.page A l) ∧
      Slice.Decoded (Select.packet A l) i.val r := by
    obtain ⟨_,C,r,c,_,width,one,decoded⟩ := all _ i.property
    have ok : Shore.page A l ∈ Shore.dom := NativeSafety.uniformCompactDomain_own A l
    refine ⟨r, member.mpr (compulsory (c:=C.encode) ⟨c.2,width,?_⟩),decoded⟩
    intro y _
    rw [demand,Shore.applies,and_iff_right ok]
    exact one y
  choose row hit label using pick
  let f : ↥D → ↥(forcedSet (Shore.page A l)) := fun i => ⟨row i,hit i⟩
  have inj : Function.Injective f := by
    intro i k eq
    have same : row i = row k := congrArg Subtype.val eq
    have a := label i
    rw [same] at a
    exact Subtype.ext (Slice.unique a (label k))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- Shorten the time supplied by Bare.enough if it would run past the
scan. Either its own density estimate or the shortened scan suffices. -/
theorem capacity (n : ℕ) :
    ∃ N, ∀ l, N ≤ (Shore.page srcM l).length →
      2*n ≤ (forcedSet (Shore.page srcM l)).card := by
  obtain ⟨u,v,rep⟩ := Motion.eventual (Physical.model srcM).predict
  have pos : 0 < Bare.price srcM u v := by unfold Bare.price Plain.coeff; positivity
  obtain ⟨K,N,k,all⟩ := Bare.enough srcM _ u pos
  refine ⟨max N (max (K*(2*n)) (2*n+2)), fun l high => ?_⟩
  let m := (Shore.page srcM l).length
  obtain ⟨big,other⟩ := max_le_iff.mp high
  obtain ⟨bound,size⟩ := max_le_iff.mp other
  obtain ⟨t,large,count,start,clock,pay⟩ := all l big
  let r := min t m
  have le : r ≤ t := min_le_left .. 
  have limit : r ≤ m := min_le_right ..
  have ok : 0 < r := lt_min (by omega) (show 0 < (Shore.page srcM l).length by omega)
  have budget : (Bare.price srcM u v * (m+r+1))^2 ≤ m^3 := by
    apply le_trans _ pay
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left le m) 1)) _
  have time : Bare.stopAt srcM l r ≤ (Select.packet srcM l).d := by
    apply le_trans _ clock
    rw [Bare.stopAt,Bare.stopAt,Finish.macro_formula,Finish.macro_formula]
    exact Nat.add_le_add_left (Nat.sub_le_sub_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))
        (Nat.mul_le_mul_left _ le)) 1) _
  obtain ⟨z,path,_,_⟩ := Feedback.Native.Example.physical (Shore.page srcM l)
  have len : r ≤ 2*m+4+2 := by omega
  rw [←Nat.add_sub_of_le len] at path
  obtain ⟨_,prefixPath,_⟩ := TM.reachesIn_split_internal (a:=r) path
  apply le_trans _ (mandatory (Bare.build srcM l (fun _ => False)
    rep start prefixPath ok time budget))
  by_cases h : t ≤ m
  · rw [show r=t from min_eq_left h]
    exact Nat.le_of_mul_le_mul_left
      ((bound.trans (Nat.le_self_pow (by decide : 3≠0) _)).trans count) k
  · rw [show r=m from min_eq_right (le_of_not_ge h)]
    have d := Bare.return_count srcM l m
    have hm : 2*n+2 ≤ m := size
    have g := Nat.mul_le_mul_left (3*(0+1)*m) (show 1 ≤ m-1 by omega)
    omega

theorem cofinal (n : ℕ) :
    ∃ H, ∀ l ≥ H, let p := Shore.page srcM l
      p ∈ Shore.dom ∧ p ∉ Shore.Q ∧ ¬Shore.real srcM l ∧ Nonempty (OriginCut.Pairs p n) := by
  obtain ⟨N,enough⟩ := capacity n
  obtain ⟨M,all⟩ := Feedback.Native.Example.arbitrary
  refine ⟨max M (2^N),fun l h => ?_⟩
  obtain ⟨v,w⟩ := max_le_iff.mp h
  obtain ⟨e,bad,_⟩ := all l v
  have wide : N < (selfPadded (nativePackedCompilerTM srcM) l).length.size := by
    apply Nat.lt_size.mpr
    simp only [selfPadded,List.length_append,List.length_replicate]
    omega
  have size : N ≤ (Shore.page srcM l).length := by
    rw [Shore.page,selfPacket,pair_length,Nat.size_eq_bits_len]
    omega
  exact ⟨e.1,e.2.1,bad,OriginCut.pairs (enough l size)⟩

theorem negative (n : ℕ) :
    ∃ (k : ℕ) (A : TM k) (l : ℕ), let p := Shore.page A l
      p ∈ Shore.dom ∧ p ∉ Shore.Q ∧ ¬Shore.real A l ∧ Nonempty (OriginCut.Pairs p n) := by
  obtain ⟨H,g⟩ := cofinal n
  exact ⟨0,srcM,H,g H le_rfl⟩

end
end FinalWeave.ShoreFoil
#print axioms FinalWeave.ShoreFoil.mandatory
#print axioms FinalWeave.ShoreFoil.capacity
#print axioms FinalWeave.ShoreFoil.cofinal
#print axioms FinalWeave.ShoreFoil.negative
