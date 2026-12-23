import CutIssue
import CutGhost

/-! The monitor and the sealed time comparison are charged together. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

theorem dark_code (w : Windows P n H) (hot : Author F) (init : Verdict.entry P F) :
    ∃ C, within P.w n C ∧ ∀ r∈rows P,
      ¬clears P.D P.w P.d P.cfg P.state C r → ghost P F H r := by
  obtain ⟨x,y,z,k,c⟩ := info w
  obtain ⟨G,g,l,p⟩ := circuit w.base y w.codec x z F
  obtain ⟨v,b,t⟩ := Stop.compile w.codec g
  have m : 0<n := lt_of_lt_of_le (Nat.two_pow_pos P.D.w) w.room.1
  obtain ⟨_,_,u⟩ := Verdict.cheap w.clk m w.codec F
  let A := reader P id (Groups.labels (Coast.Native.width P.w) G)
  have big : n+1+H<2^P.w := lt_trans (Nat.lt_succ_self _) k
  have cost : (Stop.circuit P G).encode.length≤n^3 :=
    b.trans ((Coast.Table.mono l).trans c)
  refine ⟨Stop.circuit P G,⟨v,cost⟩,fun r e bad => ?_⟩
  have g : testTrialBits P.D.toTM P.cfg P.d P.w P.state (Stop.last P A) r≠true :=
    mt (Stop.test_eq t r).mpr bad
  exact exposure w.base big w.codec p u hot init w.neg e g

theorem separated (v : realRow P j r) (u : ghost P F H r) : False := by
  obtain ⟨m,a,v,g,_,c⟩ := v
  obtain ⟨s,_,x,y,z,f,_,_,_,_,h⟩ := u
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Trial.closure.inj (Option.some.inj (g.symm.trans f))
  exact h c.1

end
end KnotRoundTrip.Next.Shore.Cut
