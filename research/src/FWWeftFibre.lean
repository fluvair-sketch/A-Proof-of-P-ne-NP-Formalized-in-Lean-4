import FWQuantJoint

/-! A family with simultaneous agreement of the whole present answer
    and the initial reports on both printed boards.  The dimension
    parameter M is free up to the original cubic allowance. -/
namespace FinalWeave.WeftFibre
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
open Pairs (Input)
open CoastlineQ.Own.Cube.Bundle (stride)
open Feedback.Native (chooses)
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section
variable {p : Bits} {K n M α : ℕ} {F : Bits → Bits} {T : Finset Bits}

theorem cap (rates : Rates p K n) (pos : 0<K)
    (large : 200*K≤p.length) (size : M≤p.length^3) (letters : α≤p.length) :
    2*α + ((6*p.length+1)*M+1) ≤ n/2-stride p := by
  let N := p.length
  have le : 1≤N := by unfold N;omega
  have first : 2*α + ((6*N+1)*M+1) ≤ 10*N^4 := by
    have mid : (6*N+1)*M ≤ 7*N*N^3 := Nat.mul_le_mul (by omega) size
    rw [show 7*N*N^3=7*N^4 by ring] at mid
    have low : N ≤ N^4 := Nat.le_self_pow (by decide) _
    change α≤N at letters
    omega
  apply first.trans
  apply Nat.le_of_mul_le_mul_left _ (show 0<20*K by positivity)
  calc
    _ = 200*K*N^4 := by ring
    _ ≤ N^2*N^4 := Nat.mul_le_mul_right _ (large.trans (Nat.le_self_pow (by decide) _))
    _ = N^6 := by ring
    _ ≤ _ := rates.states

theorem small (rates : Rates p K n) (M : ℕ) :
    (n+1)^M < 2^((6*p.length+1)*M+1) := by
  have low : p.length^6 ≤ 2^(6*p.length) := by
    rw [Nat.mul_comm 6, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have step : n+1 ≤ 2^(6*p.length+1) := by
    rw [pow_succ]
    have pos := Nat.two_pow_pos (6*p.length)
    have le := rates.cap.trans low
    omega
  calc
    _ ≤ (2^(6*p.length+1))^M := Nat.pow_le_pow_left step _
    _ = 2^((6*p.length+1)*M) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem extract (s : Supply) (core : Core p T) (pick : chooses F)
    (P : Pairs p n) (rates : Rates p K n) (z : Bits)
    (pos : 0<K) (large : 200*K≤p.length) (size : M≤p.length^3)
    {A : List (List ℕ)}
    (legal : ∀ u v, PNP.TriangleSimulation.signature s.reader.level (pair u v)∈A)
    (letters : A.toFinset.card≤p.length) :
    ∃ (S : Finset (Input n)) (c : Bits), (n+1)^M<S.card ∧
      Pairs.Uniform P F T S c ∧ Pairs.SameTail S (n/2) ∧
      (∀ x∈S, ∀ y∈S, IndexSAT.report s P x []=IndexSAT.report s P y []) ∧
      ∀ x∈S, ∀ y∈S, Refund.view s P z x=Refund.view s P z y := by
  obtain ⟨U,c,count,ok,tails⟩ := P.fibre core pick rates.fee.le (Nat.div_le_self ..)
  let d := (6*p.length+1)*M+1
  let alphabet := A.toFinset ×ˢ A.toFinset
  let see (x) := (IndexSAT.report s P x [],Refund.view s P z x)
  have lim (x) (_ : x∈U) : see x∈alphabet := Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr (legal _ _),List.mem_toFinset.mpr (legal _ _)⟩
  have enough : alphabet.card*2^d≤U.card := by
    have a : A.toFinset.card≤2^A.toFinset.card := Nat.lt_two_pow_self.le
    have bound : alphabet.card ≤ 2^(2*A.toFinset.card) := by
      rw [show alphabet=A.toFinset ×ˢ A.toFinset from rfl,Finset.card_product,two_mul,pow_add]
      exact Nat.mul_le_mul a a
    exact (Nat.mul_le_mul_right _ bound).trans
      ((pow_add 2 _ _).symm.trans_le
        ((Nat.pow_le_pow_right (by decide) (cap rates pos large size letters)).trans count))
  have nonempty : U.Nonempty := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_le count)
  obtain ⟨f,inj,mem,same⟩ := IndexSAT.pick_group (E:=d) see lim enough nonempty
  let S := Finset.univ.image f
  have sub : S ⊆ U := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem i
  have agree (x) (hx : x∈S) (y) (hy : y∈S) : see x=see y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact same i j
  refine ⟨S,c,?_,⟨fun x h => ok.1 x (sub h),
    fun x h y m => ok.2 x (sub h) y (sub m)⟩,fun x h => tails _ (sub h),
    fun x h y m => congrArg Prod.fst (agree _ h _ m),
    fun x h y m => congrArg Prod.snd (agree _ h _ m)⟩
  rw [show S=Finset.univ.image f from rfl, Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_fin]
  exact small rates M

end
end FinalWeave.WeftFibre
#print axioms FinalWeave.WeftFibre.cap
#print axioms FinalWeave.WeftFibre.small
#print axioms FinalWeave.WeftFibre.extract
