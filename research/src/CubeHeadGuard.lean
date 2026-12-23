import CubeInit

/-! Isolate the ordered work/output head pair at time zero.  At all
other times nothing is allowed.  The halt guard charges the actual
predicate, even for a counterfactual halted starting state. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Ink}

def held (P : Packet) (C : RawCircuit) :=
  ∀ t m a v, NativeFits P.w t m a →
    (inv P C t m a v=true ↔ t=0 ∧ a≠Slice.heads m ∧
      (m.state=P.D.toTM.qhalt → dangerB a v=false))

theorem build (P : Packet) (fit : P.D.w<P.w) :
    ∃ C, C.WellFormed (width P.w) ∧ C.length≤48*(P.w+1) ∧ held P C := by
  obtain ⟨D,w,u,clock⟩ := Slice.cutoff P.D P.w 0 (Nat.two_pow_pos _)
  obtain ⟨B,f,p,safe⟩ := Raw.terminal_controls P fit true
  obtain ⟨A,a,c,joint⟩ := Own.merge (P:=P) w f
  obtain ⟨G,g,k,read⟩ := Slice.mask P 0 (Nat.two_pow_pos _) A a
  refine ⟨G,g,by omega,fun t m loc val good => ?_⟩
  have r : inv P D t m loc val=true ↔ t≤0 := clock _ _ _ _ good.1
  have b : inv P B t m loc val =
      if m.state=P.D.toTM.qhalt then !(dangerB loc val) else true :=
    safe _ _ _ _ good.2.2.2.2
  rw [read t m loc val good,joint,NativeJoin.meet,Bool.and_eq_true,r,b]
  by_cases hit : m.state=P.D.toTM.qhalt <;> by_cases d : t=0 <;>
    simp [hit,d,and_comm]

theorem small {n : ℕ} (len : P.w=2*n+3) (big : 131072≤n)
    (wf : C.WellFormed (width P.w)) (low : C.length≤48*(P.w+1)) : C.encode.length≤n^3 := by
  have gate : C.length≤100*n := by omega
  have wires : width P.w≤15*n := by unfold width;omega
  have l := RawCircuit.encode_length_le _ _ C rfl wf.2
  have k := Nat.mul_le_mul gate
    (show 2*(width P.w+C.length)+5≤231*n by omega)
  have a : n≤n^2 := Nat.le_self_pow (by decide) n
  have b : 131072*n^2 ≤ n^3 := by rw [pow_succ n 2,Nat.mul_comm (n^2)];exact Nat.mul_le_mul_right _ big
  rw [show 100*n*(231*n)=23100*n^2 by ring] at k
  omega

theorem cannot_hold (h : held P C) (b : NativeFits P.w t m (NativeJoin.heads m))
    (ink : Ink) : inv P C t m (NativeJoin.heads m) ink ≠ true := by
  intro g
  have same : NativeJoin.heads m=Slice.heads m := by funext i;fin_cases i <;> rfl
  exact ((h _ _ _ _ b).mp g).2.1 same

theorem forbid (h : held P C) (bad : m.state=P.D.toTM.qhalt) (d : dangerB a v=true)
    (range : ∀ i, addressAtMost (2^P.w-1) (a i)) : inv P C t m a v≠true := by
  have lim (n : ℕ) : Stop.clip P.w n<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have l := h (Stop.clip P.w t) (Stop.project P.w m) a v ⟨lim _,lim _,lim _,lim _,range⟩
  have eq : inv P C (Stop.clip P.w t) (Stop.project P.w m) a v=inv P C t m a v :=
    congrArg (Binary.observe C) (Stop.sameQuery ..)
  exact fun yes => Bool.false_ne_true (((l.mp (eq.trans yes)).2.2 bad).symm.trans d)

end
end KnotRoundTrip.Next.Saturation.Head
