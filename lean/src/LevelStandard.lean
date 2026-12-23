import LevelNative

/-! This transfer is internal to Lean. Use the archived quadratic
multitape replay, then lift the short-address guard. In particular
the degree-5 verifier escapes linear time for ordinary multitape
machines, with no two-tape simulation hypothesis. -/
namespace KnotRoundTrip.Next.Shore.Level
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Slim (openAt transfers scale)
open PNPBlueprint.ClockDescent.BinaryClock (log_poly_eventually_linear)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n w u H r c k d j B : ℕ} {M : TM 1} {z : Bits}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack)
variable {A : TM k} {T : ℕ → ℕ} {pad t : ℕ}

theorem native_fits (v : real A pad)
    {f : Cfg 1 (fixedNativeDesc A).toTM.Q}
    (run : (fixedNativeDesc A).toTM.reachesIn H (rawCompilerCheckpoint A (suffix pad)) f)
    (done : (fixedNativeDesc A).toTM.halted f)
    (a : (fixedNativeDesc A).w<u)
    (b : (page A pad).length+1+H<2^u) (l : u+1≤(pack A pad).w)
    (cost : Coast.Table.price (Coast.Native.width (pack A pad).w)
      (Slim.count (pack A pad).w u H) ≤ (page A pad).length^B) :
    page A pad∈series B := by
  have clk : (pack A pad).w=2*(page A pad).length+3 := time_level _ _
  have g : H≤(pack A pad).d := by
    rw [Stretch.span_exact]
    exact (show H≤2^u by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨C,j,_,t⟩ := Slim.upper (P:=pack A pad) (negative v) a (Slim.radius A pad) b l run done g
  refine (admitted _ _).mpr ⟨uniformCompactDomain_own _ _,C.encode,t.trans cost,
    fun z _ => (applies _ _ _).mpr ⟨uniformCompactDomain_own _ _,?_⟩⟩
  exact (worker _ _ _ _).trans (congrArg (fun b => [b]) (j.2 z))

theorem threshold (p : 1≤r) (C k : ℕ) :
    ∃ m, ∀ n≥m, ∀ H t, t≤C*n^r → H≤Stretch.tail k n t →
      light (2*r) (Stretch.coef k C+1) 0 n H := by
  refine ⟨1,fun n l H t d f => ?_⟩
  have b := Stretch.run_bill k l p d
  have e : n≤n^(2*r) := by simpa using Nat.pow_le_pow_right l (show 1≤2*r by omega)
  rw [light,Nat.pow_zero,Nat.mul_one,Nat.add_mul];omega

theorem cut (p : 1≤r) (d : A.DecidesInTime (series (4*r+1)) T) (u : BigO T (·^r)) : False := by
  obtain ⟨l,v⟩ := Strategy.late d u (by omega)
  obtain ⟨C,m,c⟩ := Complexity.BigO.exists_nat_bound u
  obtain ⟨s,a⟩ := threshold p C k
  let X := fixedNativeDesc A
  obtain ⟨x,f⟩ := numeric (2*r) (Stretch.coef k C+1) 0 X.w
  let b := max m (max s x)
  let pad := max l (2^b)
  have big := Stretch.grows A b pad (le_max_right _ _)
  obtain ⟨q,g⟩ := max_le_iff.mp big
  obtain ⟨j,w⟩ := max_le_iff.mp g
  obtain ⟨y,no⟩ := v pad (le_max_left _ _)
  obtain ⟨z,t,h,u,e,_⟩ := d (page A pad)
  obtain ⟨H,steps,o,run,stop,_⟩ := Stretch.after_prep u e
  have small := a _ j H _ (h.trans (c _ q)) steps
  obtain ⟨size,space,l,price⟩ := f _ w _ small
  have clk : (pack A pad).w=2*(page A pad).length+3 := time_level _ _
  rw [show 2*(2*r)+1=4*r+1 by omega] at price
  apply no
  refine native_fits y run stop size space (clk.symm ▸ l) ?_
  rw [clk];exact price

theorem strict (r : ℕ) (p : 1≤r) : series (4*r+1)∉DTIME (·^r) := by
  rintro ⟨k,D,T,d,u⟩
  exact cut p d u

theorem five : series 5∉DTIME (·^1) := strict 1 le_rfl

end
end KnotRoundTrip.Next.Shore.Level
