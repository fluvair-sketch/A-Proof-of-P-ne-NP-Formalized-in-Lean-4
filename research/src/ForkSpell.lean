import ForkTotal

/-! Reuse the original FORBID codec and change only the low tag.
This avoids dropping the maximum legal head index from the theorem. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

theorem old_state (d : decodeTrialBits (k:=2) P.w P.state r=some (.forbid t m a u)) :
    P.state (readNatField r (2+P.w) P.w)=some m.state := by
  unfold decodeTrialBits at d
  split at d
  · cases d
  dsimp only at d
  split at d
  all_goals try simp at d
  all_goals cases x : P.state (readNatField r (2+P.w) P.w) <;> simp [x,Option.bind] at d
  obtain ⟨_,e,_,_⟩ := d
  subst m
  rfl

theorem retag (l : r.length=trialBitLength 2 P.w)
    (d : decodeTrialBits (k:=2) P.w P.state r=some (.forbid t m a u)) :
    ∃ z b v, decodeTrialBits (k:=2) P.w P.state z=some (.closure t m b v) := by
  let z : Bits := [false,true] ++ r.drop 2
  have e : z.length=trialBitLength 2 P.w := by
    simp only [z,List.length_append,List.length_cons,List.length_nil,List.length_drop,l,
      trialBitLength]
    omega
  have field (k) : readNatField z (2+k) P.w=readNatField r (2+k) P.w := by
    unfold readNatField
    have h : z.drop 2=r.drop 2 := rfl
    rw [←List.drop_drop,h,List.drop_drop]
  have tag : readNatField z 0 2=1 := rfl
  have st : P.state (readNatField z (2+P.w) P.w)=some m.state := by
    rw [field];exact old_state d
  obtain ⟨time,x,y,w,_⟩ := forbid_fields _ _ _ _ _ _ d
  have t₀ : readNatField z 2 P.w=t := (field 0).trans time.symm
  have q : (⟨m.state,readNatField z (2+2*P.w) P.w,readNatField z (2+3*P.w) P.w,
      readNatField z (2+4*P.w) P.w⟩ : Meta P.D.toTM.Q)=m := by
    rw [field,field,field,←x,←y,←w]
  refine ⟨z,initialAddr P.w z,closureOldAddressed P.w z,?_⟩
  unfold decodeTrialBits
  rw [ite_eq_right (not_ne_iff.mpr e)]
  dsimp only
  rw [tag]
  simp only [st,Bind.bind,Option.bind,t₀,q]
  rfl

theorem prints (h : Stop.Codec P) (b : NativeFits P.w t m a) (v : Old) :
    ∃ r∈CoastlineQ.Quant.rows P, decodeTrialBits P.w P.state r=some (.closure t m a v) := by
  obtain ⟨s,l,d⟩ := Stop.spelling h t m a (fun _ => Γ.blank) b.2.2.2.2
  have q : Stop.project P.w m=m := by
    unfold Stop.project Stop.clip
    rw [Nat.fromBits_toBits b.2.1,Nat.fromBits_toBits b.2.2.1,Nat.fromBits_toBits b.2.2.2.1]
  rw [q,Stop.clip,Nat.fromBits_toBits b.1] at d
  obtain ⟨z,x,u,p⟩ := retag l d
  exact Stop.recode p a v b.2.2.2.2

end
end KnotRoundTrip.Next.Shore.Fork
