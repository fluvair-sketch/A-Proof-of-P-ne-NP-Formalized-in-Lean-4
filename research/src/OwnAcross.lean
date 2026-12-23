import OwnGate
import OwnFields

/-! A state and head restriction can use authentic old head symbols.
Only its conjunction with the weak filter is required to be inductive. -/
namespace CoastlineQ.Own.Across
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open NativeJoin (prior meet Old)
open scoped Classical
noncomputable section
variable {P : Packet} {Z : Zones P.D.toTM} {n : ℕ}
    {R A : BoolInv 2 P.D.toTM.Q} {F : Meta P.D.toTM.Q → Prop}

structure Rule (P : Packet) (Z : Zones P.D.toTM) (F : Meta P.D.toTM.Q → Prop) : Prop where
  initial : F (Stop.project P.w (viewMeta P.cfg))
  step : ∀ (m : Meta P.D.toTM.Q) (v : Old), Z.valid m.state → m.state≠P.D.toTM.qhalt →
    F m → (v (.inr false)=Γ.start ↔ m.workHead=0) →
    (v (.inr true)=Γ.start ↔ m.outHead=0) → F (Stop.project P.w (Staged.after P m v))

theorem fixed {w t} {Q : Type} {m : Meta Q} {a : Addr}
    (fit : NativeFits w t m a) : Stop.project w m=m := by
  rw [Stop.project,Stop.clip,Stop.clip,Stop.clip,Nat.fromBits_toBits fit.2.1,
    Nat.fromBits_toBits fit.2.2.1,Nat.fromBits_toBits fit.2.2.2.1]

def sees (P : Packet) (F : Meta P.D.toTM.Q → Prop) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, (∀ i, addressAtMost (2^P.w-1) (a i)) →
    (A t m a v=true ↔ F (Stop.project P.w m))

theorem render (h : Early.Tests P.D P.w n (fun _ m _ _ => F m)) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤n ∧ sees P F (inv P C) := by
  obtain ⟨G,w,c,h⟩ := h
  obtain ⟨wf,e,read⟩ := Raw.render (width P.w) G (by unfold width;omega) w
  refine ⟨_,wf,e.trans_le c,fun t m a v small => ?_⟩
  have clip (i : ℕ) : Stop.clip P.w i<2^P.w := by
    rw [Stop.clip,Nat.fromBits_toBits_mod];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have fit : NativeFits P.w (Stop.clip P.w t) (Stop.project P.w m) a :=
    ⟨clip t,clip _,clip _,clip _,small⟩
  change Binary.observe _ (query P.D P.w t m a v)=true ↔ _
  rw [read _ (KnotRoundTrip.Next.Coast.Native.fixed _ _ _),←Stop.sameQuery P.D P.w t m a v]
  exact h _ _ _ _ fit

theorem invariant (codec : Stop.Codec P) (law : Law P.D.toTM Z)
    (mark : startOK P) (e : Entry Z P.cfg.state) (rule : Rule P Z F)
    (obs : sees P F A) (read : measured P Z false R) :
    closed P (meet A R) := by
  intro r ok
  have pos : 0<P.w := Nat.zero_lt_of_lt codec.fit
  have inside := ok.2
  unfold Stop.interior at inside
  rw [testTrialBits]
  cases d : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [d] at inside
    cases z with
    | forbid => exact inside.elim
    | initial a =>
      simp only [testTrial]
      split
      · have h := Stop.initialBound (P:=P) d
        exact (Bool.and_eq_true _ _).mpr
          ⟨(obs _ _ _ _ h).mpr rule.initial,Own.initial mark e read h⟩
      · rfl
    | closure t m a v =>
      apply (Stop.transition _ _ _ _ _ _).mpr
      intro act old
      refine (Bool.and_eq_true _ _).mpr
        ⟨?_,guarded law read pos (by simp) d act old⟩
      obtain ⟨prev,marked⟩ := lift_prior old
      obtain ⟨slots,heads⟩ := Early.oldFits (P:=P) d
      have ctrl := (direct read heads).mp (NativeJoin.heads_available marked)
      have priorF := (obs _ _ _ _ heads.2.2.2.2).mp (NativeJoin.heads_available prev)
      rw [fixed heads] at priorF
      exact (obs _ _ _ _ slots.2.2.2.2).mpr (rule.step m v ctrl.1 act.2.1 priorF
        (ctrl.2.2.1 0) (ctrl.2.2.1 1))

def shield (P : Packet) (F : Meta P.D.toTM.Q → Prop) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ closed P (inv P C) ∧
    ∀ t m a v, NativeFits P.w t m a → inv P C t m a v=true → F m

theorem build {k : ℕ} (codec : Stop.Codec P) (law : Law P.D.toTM Z)
    (mark : startOK P) (e : Entry Z P.cfg.state) (rule : Rule P Z F)
    (test : Early.Tests P.D P.w n (fun _ m _ _ => F m))
    (filter : Early.Tests P.D P.w k (fun _ m a v => Hold Z false m a v)) :
    ∃ G : RawCircuit, shield P F G ∧ G.length≤n+k+1 := by
  obtain ⟨C,u,h,a⟩ := render (P:=P) test
  obtain ⟨D,v,s,b⟩ := print_filter (P:=P) filter
  obtain ⟨G,w,l,m⟩ := merge (P:=P) u v
  refine ⟨G,⟨w,?_,?_⟩,by omega⟩
  · rw [m]
    exact invariant codec law mark e rule a b
  · intro t q y z fit adm
    rw [m,meet,Bool.and_eq_true] at adm
    have f := (a _ _ _ _ fit.2.2.2.2).mp adm.1
    rw [fixed fit] at f
    exact f

end
end CoastlineQ.Own.Across
#print axioms CoastlineQ.Own.Across.invariant
#print axioms CoastlineQ.Own.Across.build
