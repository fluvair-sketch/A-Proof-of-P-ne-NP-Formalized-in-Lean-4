import ExitGhost
import ShoreLink

/-! A fixed true-write lookup on the literal self packets. Two
rows force a change of one old answer, not a global obstruction
of size two. All costs are paid with the original short length. -/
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

open Canonical (frame tests acceptsOld incompatible)
variable {D : TM k} {C : RawCircuit} {i : Key P.D.toTM} {H : ℕ}
def Repaired (P : Packet) (n : ℕ) (i : Key P.D.toTM) (C : RawCircuit) (H : ℕ) :=
  ∃ z y j m, H≤j ∧ frame P i true C z j m ∧ m.state=i.1 ∧ m.outHead=1 ∧
    acceptsOld P i true j m C ∧ ¬genuine P i j m ∧ ¬reverse P i j m ∧
    incompatible P i true j m z y ∧ ¬(tests P C z ∧ tests P C y) ∧
    ∃ G, within P.w n G ∧ tests P G z ∧ tests P G y ∧ ¬acceptsOld P i true j m G
theorem repair (h : Negative P.D P.w P.d P.cfg) (big : 1024≤n)
    (clk : P.w=2*n+3) (e : Counterpair P i C H) : Repaired P n i C H := by
  obtain ⟨z,y,j,m,d,u,v,w,g,a,b,c,s⟩ := e
  have l : ({z,y} : Finset Bits).card≤limit n := by
    have q : 32≤Nat.sqrt n := Nat.le_sqrt.mpr big
    have p := Nat.mul_le_mul big q
    have := Finset.card_insert_le z ({y} : Finset Bits)
    rw [Finset.card_singleton] at this
    unfold limit;omega
  obtain ⟨G,r,p,t⟩ := Coast.Native.small h P.state big clk {z,y} l
  have ok : tests P G z ∧ tests P G y := ⟨t _ (by simp),t _ (by simp)⟩
  exact ⟨z,y,j,m,d,u,v,w,g,a,b,c,s,G,⟨r,p⟩,ok.1,ok.2,fun v => c.2 G v ok⟩

def witnessed (D : TM k) (i : Key (fixedNativeDesc D).toTM) (H pad : ℕ) :=
  let p := page D pad
  let P := pack D pad
  concrete D i pad ∧ 1024≤p.length ∧ all_fit p ∧
   (∃ S, Obstruction p S ∧ Shore.H p S (S.card-2)) ∧
   spare P p.length (probe P (rule D)) ∧
   ∀ C, spare P p.length C → Repaired P p.length i C H

set_option maxHeartbeats 1400000 in
theorem events {U : ℕ → ℕ} {a : ℕ} (d : D.DecidesInTime Q U) (t : BigO U (·^a)) :
    ∃ i∈Stop.exits (fixedNativeDesc D).toTM, i.1=(rule D).hot ∧
    Side.overwrite (fixedNativeDesc D).toTM i ∧
    ∀ H n, ∃ pad, n≤(page D pad).length ∧ witnessed D i H pad := by
  obtain ⟨i,v,u,b,many⟩ := recurrent d t
  refine ⟨i,v,u,b,fun H n => ?_⟩
  let X := fixedNativeDesc D
  obtain ⟨pad,l,f⟩ := many (max (max n 1024)
    (max (Delay.cost X*(H+1)^2) (2*Delay.factor X*coeff X)))
  obtain ⟨p,q⟩ := max_le_iff.mp l
  obtain ⟨r,z⟩ := max_le_iff.mp p
  obtain ⟨a,g⟩ := max_le_iff.mp q
  have leg := f.1
  have clk : (pack D pad).w=2*(page D pad).length+3 := time_level _ _
  have pos : 4≤(page D pad).length := by omega
  obtain ⟨w,k,c,_⟩ := small (P:=pack D pad) (b:=2*Delay.factor X)
    (n:=(page D pad).length) (by omega) g clk (codec leg) (rule D) (enter D pad)
  obtain ⟨S,u,y,_⟩ := Shore.genuine leg z
  refine ⟨pad,r,f,z,arbitrary leg z,⟨S,u,y⟩,⟨w,c,k⟩,fun C h => ?_⟩
  apply repair (P:=pack D pad) (negative leg) z clk
  exact delay (P:=pack D pad) (negative leg) (codec leg) clk pos f.2.2.2.1 a h

theorem conditional (eq : Complexity.P = NP) :
    ∃ (k a : ℕ) (D : TM k) (U : ℕ → ℕ), D.DecidesInTime Q U ∧ BigO U (·^a) ∧
      ∃ i∈Stop.exits (fixedNativeDesc D).toTM, i.1=(rule D).hot ∧
      Side.overwrite (fixedNativeDesc D).toTM i ∧
      ∀ H n, ∃ pad, n≤(page D pad).length ∧ witnessed D i H pad := by
  have v : Q∈Complexity.P := (reinforced eq).1
  obtain ⟨a,k,D,T,p,w⟩ := Set.mem_iUnion.mp v
  exact ⟨k,a,D,T,p,w,events p w⟩

end
end KnotRoundTrip.Next.Shore.Verdict
