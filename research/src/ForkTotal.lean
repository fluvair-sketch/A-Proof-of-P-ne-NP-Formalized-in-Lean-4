import ForkPrior

/-! Arbitrary consistent choices on the counterfactual pairs and
the exact frozen trajectory together pass every original test. -/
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

theorem bounds (neg : Negative P.D P.w P.d P.cfg)
    (d : t≤P.d) (l : ∀ i, addressAtMost (2^P.w-1) (a i))
    (v : Cut.Known P t m a u) :
    NativeFits P.w t m a := by
  obtain ⟨B,e,f⟩ := neg.space
  obtain ⟨_,x,y,z⟩ := Cut.fields P e t
  rw [v.1];unfold Cut.states
  exact ⟨by omega,by omega,by omega,by omega,l⟩

theorem licensed (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (base : Cut.Limited P n)
    (read : renders P F R A) (l : compatible R) (r : Bits) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state A r=true := by
  unfold testTrialBits
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some test =>
    cases test with
    | initial a =>
      simp only [testTrial]
      split
      · have q : Cut.Known P 0 (viewMeta P.cfg) a (fun j => viewCell P.cfg (a j)) :=
          ⟨rfl,fun _ => rfl⟩
        exact (read _ _ _ _ (bounds neg (Nat.zero_le _) (Stop.initialBound d) q)).mpr (.inl q)
      rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act old
      have q := Cut.next base (true_parent neg au read l d act old) act.2.1
      exact (read _ _ _ _ (bounds neg act.1 (Stop.closureBound d) q)).mpr (.inl q)
    | forbid t m a v =>
      simp only [testTrial]
      split
      · next g =>
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro x
        rcases (read _ _ _ _ (Clip.valid d)).mp x with h|h
        · exact Bool.false_ne_true ((Cut.no_danger neg h g.2.1).symm.trans g.2.2.2)
        exact au.1 (h.1.1.symm.trans g.2.1)
      rfl

def truth (P : Packet) (F : Verdict.Rule P.D.toTM) (R : Paint) (x : Bits) : Bool :=
  decide (∃ t m a u, NativeFits P.w t m a ∧ query P.D P.w t m a u=x ∧ idea P F R t m a u)

theorem realize (h : Stop.Codec P) (F : Verdict.Rule P.D.toTM) (R : Paint) :
    ∃ C : RawCircuit, C.WellFormed (Coast.Native.width P.w) ∧
      C.encode.length≤Coast.Table.charge (Coast.Native.width P.w)
        ((Coast.Native.words (Coast.Native.width P.w)).card+1) ∧ renders P F R (Pivot.bit P C) := by
  let w := Coast.Native.width P.w
  let S := Coast.Native.words w
  have q : ∀ x∈S, x.length=w := fun _ k => (Coast.Native.words_iff _ _).mp k
  obtain ⟨C,u,b,r⟩ := Coast.Table.fit w (by unfold w Coast.Native.width;omega)
    S (truth P F R) q (Nat.le_succ S.card) (Nat.succ_pos _)
  refine ⟨C,u,b,fun t m a v fit => ?_⟩
  have k : query P.D P.w t m a v∈S := (Coast.Native.words_iff _ _).mpr (fixed _ _ _)
  change (C.eval? (query P.D P.w t m a v)).getD false=true ↔ _
  rw [r _ k,Option.getD_some,truth,decide_eq_true_iff]
  constructor
  · rintro ⟨s,n,b,x,d,e,w⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Coast.Native.injective h.fit d fit e
    exact w
  exact fun y => ⟨t,m,a,v,fit,rfl,y⟩

end
end KnotRoundTrip.Next.Shore.Fork
