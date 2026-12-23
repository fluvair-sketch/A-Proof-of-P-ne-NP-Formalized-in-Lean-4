import ExitCost
import ExitPacket

/-! The probe is independent of the coverage target. On any active
terminal row with a positive output, inherited values are excluded.
The transition comes from one designated state with its output
head at physical cell 1. This need not be a reachable row. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

variable {S : Finset Bits} {m : Meta P.D.toTM.Q} {a : Loc} {v : Old}

theorem fires (h : implements P F S) (codec : Stop.Codec P)
    (act : Stop.fires P t m a v) (p : prior (reader P id S) t m a v=true)
    (danger : dangerB a (Staged.contents P m a v)=true) :
    m.outHead=1 ∧ m.state=F.hot ∧
      (P.D.toTM.δ m.state (P.cfg.input.cells m.inputHead)
        (fun _ => v (.inr false)) (v (.inr true))).2.2.1.toΓ=Γ.one := by
  obtain ⟨⟨r,_,e⟩,_,halt⟩ := act
  have l := width_out (P:=P) e
  obtain ⟨valid,handle,_⟩ := read_heads h p l
  obtain ⟨armed,hot⟩ := (F.move _ valid (P.cfg.input.cells m.inputHead)
    (v (.inr false)) (v (.inr true))).2 halt
  have u : 1<2^P.w := Nat.one_lt_two_pow (show P.w≠0 by have := codec.fit;omega)
  have one := Coast.Native.faithful l u (handle armed)
  obtain ⟨i,f,g⟩ := (dangerB_correct _ _).mp danger
  unfold Staged.contents at g
  rw [f,nextCell,ite_eq_left ⟨by omega,one.symm⟩] at g
  exact ⟨one,hot g,g⟩

theorem affordable (clock : P.w=2*n+3) (l : 0<n) (c : Stop.Codec P)
    (F : Rule P.D.toTM) (u : entry P F) :
    let C := probe P F
    C.WellFormed (Coast.Native.width P.w) ∧ C.encode.length≤coeff P.D*n^2 ∧
    Stop.inductiveOn P id (Raw.labels (Coast.Native.width P.w) C) ∧
    implements P F (Raw.labels (Coast.Native.width P.w) C) := by
  obtain ⟨w,q,h⟩ := cheap clock l c F
  exact ⟨w,q,internal h u,h⟩

theorem low (clock : P.w=2*n+3) (l : 0<n) (c : Stop.Codec P)
    (F : Rule P.D.toTM) (u : entry P F) (k : Key P.D.toTM) (ne : k.1≠F.hot) :
    Raw.fits P k (coeff P.D*n^2) := by
  obtain ⟨w,q,h,p⟩ := affordable clock l c F u
  refine ⟨probe P F,⟨w,h,?_⟩,q⟩
  intro t m a v go e old
  apply Bool.eq_false_iff.mpr
  intro danger
  have f := fires p c go old danger
  exact ne ((congrArg Prod.fst e).symm.trans f.2.1)

end
end KnotRoundTrip.Next.Shore.Verdict
