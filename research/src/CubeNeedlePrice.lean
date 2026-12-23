import CubeNeedle

/-! Uniform constants for the original unary encoding. One protected
positive carrier and all its one-fact deletions fit the same cubic
envelope. No price is charged to a different-length packet. -/
namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {P : Packet} {C D : RawCircuit} {n w g K i k : ℕ}

def rate (D : TMDesc) := 7*Bare.overhead D+300
def cutoff (D : TMDesc) := 11*(rate D)^2+1

theorem invoice (pos : 0<n) (k : 0<K) (big : 11*K^2≤n)
    (gates : C.length≤K*n) (inputs : w≤K*n) (wf : C.WellFormed w) :
    C.encode.length≤n^3 := by
  have l := RawCircuit.encode_length_le _ _ C rfl wf.2
  have m := Nat.mul_pos k pos
  have a := Nat.mul_le_mul gates (show 2*(w+C.length)+5≤9*(K*n) by omega)
  have u : K*n≤(K*n)^2 := Nat.le_self_pow (by decide) _
  have bound : 11*(K*n)^2≤n^3 := by
    rw [mul_pow,←Nat.mul_assoc,pow_succ n 2,Nat.mul_comm (n^2)]
    exact Nat.mul_le_mul_right _ big
  rw [show K*n*(9*(K*n))=9*(K*n)^2 by ring] at a
  omega

theorem paid (P : Packet) (span : P.w=2*n+3) (big : cutoff P.D≤n)
    (bound : C.length≤2+Bare.overhead P.D*(P.w+1+1)+6*width P.w+7)
    (wf : C.WellFormed (width P.w)) : C.encode.length≤n^3 := by
  unfold cutoff at big
  have a : 0<n := by omega
  have cost := Nat.mul_le_mul_left (Bare.overhead P.D) (show P.w+1+1≤7*n by omega)
  have eq : rate P.D*n=Bare.overhead P.D*(7*n)+300*n := by unfold rate;ring
  refine invoice a (show 0<rate P.D by unfold rate;omega) (by omega) ?_ ?_ wf
  · unfold width at bound
    omega
  unfold width
  omega

structure Source (P : Packet) (n : ℕ) (C : RawCircuit) : Prop where
  normal : C.WellFormed (width P.w)
  length : C.encode.length≤n^3
  law : ∀ r, clears P.D P.w P.d P.cfg P.state C r
  varied : ∀ x : Addr, distinctB x=true → (∀ i, addressAtMost (2^P.w-1) (x i)) →
    ∃ D : RawCircuit, D.WellFormed (width P.w) ∧ D.encode.length≤n^3 ∧
      remove P x C D ∧ ∀ r, ¬clears P.D P.w P.d P.cfg P.state D r ↔ names P x r

theorem prepare {Q : P.D.toTM.Q → Prop} (ctrl : Bare.Protection P Q)
    (room : Head.room P) (fit : P.D.w<P.w) (span : P.w=2*n+3)
    (big : cutoff P.D≤n) : ∃ C, Source P n C := by
  obtain ⟨C,⟨wf,length⟩,valid,_⟩ := Bare.compile P Q 0 0 (Nat.zero_le _) fit
    (Nat.two_pow_pos _) (Byte.tiny false) (Byte.formed false P.w).1
  have size : C.length≤2+Bare.overhead P.D*(P.w+1+1) := by
    unfold Bare.budget at length
    rw [pow_zero] at length
    exact length
  refine ⟨C,wf,paid P span big (by omega) wf,Bare.pass ctrl valid,fun x inj lim => ?_⟩
  obtain ⟨D,d,f,u⟩ := buy P wf x
  exact ⟨D,d,paid P span big (by omega) d,u,detects room fit ctrl valid u inj lim⟩

theorem loop (pad : ℕ) (n : cutoff (machine Bare.loop)≤(Shore.page Bare.loop pad).length) :
    ∃ C, Source (Select.packet Bare.loop pad) (Shore.page Bare.loop pad).length C := by
  obtain ⟨_,v⟩ := Bare.protected_loop
  exact prepare (v pad) (Select.space _ _) (Select.codec _ _).fit (Shore.time_level _ _) n

end
end KnotRoundTrip.Next.Saturation.Wide
