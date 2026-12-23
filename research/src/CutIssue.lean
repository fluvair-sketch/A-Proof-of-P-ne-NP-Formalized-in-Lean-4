import CutWindowBill
import CutGhost

/-! The same original size pays for one chosen time cut, or
for the delayed counterfactual test. The candidates are not
claimed to be a common code across those alternatives. -/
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

structure Windows (P : Packet) (n H : ℕ) : Prop where
  clk : P.w=2*n+3
  base : Limited P (n+1)
  neg : Negative P.D P.w P.d P.cfg
  codec : Stop.Codec P
  room : ready P.D n H

theorem info (w : Windows P n H) :
    P.D.w<window n H+1 ∧ n+1+H<2^window n H ∧ window n H+1≤P.w ∧ n+1+H+1<2^P.w ∧
      Coast.Table.price (Coast.Native.width P.w) (bound P (window n H))≤n^3 := by
  let u := window n H
  obtain ⟨x,y,z⟩ := elements w.room
  have l : u+1≤P.w := by rw [w.clk];exact z
  have t := Nat.pow_lt_pow_right (by decide : 1<2) (show u<P.w from l)
  have s : n+1+H+1<2^P.w := lt_of_le_of_lt y t
  have bill := estimate (P:=P) (n:=n) (H:=H) w.clk (cap w.room)
  exact ⟨x,y,l,s,bill.trans w.room.2⟩

theorem middle (a b c : ℕ) : b≤a+b+c := by omega

theorem live_code (w : Windows P n H) (a : j≤H) :
    ∃ C, within P.w n C ∧ ∀ r,
      ¬clears P.D P.w P.d P.cfg P.state C r ↔ realRow P j r := by
  obtain ⟨x,y,z,k,c⟩ := info w
  have cut : n+1+j<2^window n H := lt_of_le_of_lt (Nat.add_le_add_left a (n+1)) y
  obtain ⟨C,v,p,q⟩ := print (P:=P) (u:=window n H) (j:=j) w.base cut x z
  have l : Slim.count P.w (window n H) (2^window n H)≤bound P (window n H) :=
    middle (Verdict.scale P.D*(P.w+1)) _ (40*(P.w+1))
  have cap : n+1+j+1<2^P.w := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_left a (n+1)) 1) k
  exact ⟨C,⟨v,p.trans ((Coast.Table.mono l).trans c)⟩,fun r => only w.neg w.base cap q r⟩

end
end KnotRoundTrip.Next.Shore.Cut
