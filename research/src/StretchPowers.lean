import StretchDiagonal

/-! Vary only the polynomial exponent of the guard budget.
No stretched inputs are used here. Each language is at level two,
and all of them have the identical row syntax and native time cut. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

open PNPBlueprint.FixedAlternation.NativeSafety
open Complexity.NTM.SingleTape (macroBound)
variable {H t a : ℕ} {c : Cfg k D.Q}
def series (b : ℕ) : Language := actualCompactQ 2 (Polynomial.X^b)

theorem in_level (b : ℕ) : series b∈SigmaP 2 := actualUniformCompactLanguage_SigmaP_two _ _
theorem admitted (b : ℕ) (p : Word) :
    p∈series b ↔ p∈dom ∧ ∃ c : Word, c.length≤p.length^b ∧ Coast.Good body Shore.width p c := by
  constructor
  · rintro ⟨a,c,l,t⟩
    rw [Polynomial.eval_pow,Polynomial.eval_X] at l
    exact ⟨a,c,l,fun r h => (applies _ _ _).mpr ⟨a,t r h⟩⟩
  rintro ⟨a,c,l,t⟩
  exact ⟨a,c,by rw [Polynomial.eval_pow,Polynomial.eval_X];exact l,fun r h => ((applies _ _ _).mp (t r h)).2⟩

theorem reflects {f : Cfg 1 (fixedNativeDesc D).toTM.Q}
    (p : (fixedNativeDesc D).toTM.reachesIn H (rawCompilerCheckpoint D (suffix pad)) f)
    (halt : (fixedNativeDesc D).toTM.halted f) (a : H≤(pack D pad).d)
    (u : 32000000*(page D pad).length^2*(H+1)^2≤(page D pad).length^b) :
    page D pad∈series b ↔ f.output.cells 1≠Γ.one := by
  constructor
  · intro v e
    obtain ⟨w,r⟩ := actualPhaseCanonical_checks D
    exact uniformCompactLanguage_sound D 2 pad H actualMeteredPhaseWord
      (Polynomial.X^b) w r (by decide) f p halt e a v
  intro no
  obtain ⟨u₁,u₂⟩ := fields D pad
  have neg : Negative (pack D pad).D (pack D pad).w (pack D pad).d (pack D pad).cfg :=
    ⟨u₁,u₂,H,f,p,halt,no⟩
  have pos : 0<(page D pad).length := by rw [page,selfPacket,pair_length];omega
  obtain ⟨C,h,_,g⟩ := Clip.upper (P:=pack D pad) neg p halt a
  have cost := g.trans ((Clip.estimate (H:=H) (time_level D pad) pos).trans u)
  refine (admitted _ _).mpr ⟨uniformCompactDomain_own _ _,C.encode,cost,fun r _ =>
    (applies _ _ _).mpr ⟨uniformCompactDomain_own _ _,?_⟩⟩
  exact (worker _ _ _ _).trans (congrArg (fun v => [v]) (h.2 r))

theorem reversal (cap : tail k (page D pad).length t≤(pack D pad).d)
    (u : 32000000*(page D pad).length^2*(tail k (page D pad).length t+1)^2≤(page D pad).length^b)
    (d : D.reachesIn t (D.initCfg (page D pad)) c) (h : D.halted c) :
    page D pad∈series b ↔ c.output.cells 1≠Γ.one := by
  obtain ⟨H,f,g,x,y,e⟩ := after_prep d h
  exact (reflects x y (f.trans cap) ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ f) 2)).trans u)).trans (not_congr e)

def coef (k C : ℕ) := 3*k+20+32*(k+2)*C*(C+1)
theorem run_bill {C : ℕ} (k : ℕ) (pos : 1≤n) (a1 : 1≤a) (l : t≤C*n^a) :
    tail k n t+1≤coef k C*n^(2*a) := by
  have p : 1≤n^a := Nat.one_le_pow _ _ pos
  have v : t+1≤(C+1)*n^a := by rw [Nat.add_mul];omega
  have q := Nat.mul_le_mul l v
  have u := Nat.mul_le_mul_left (32*(k+2)) q
  have r : n≤n^a := by simpa using Nat.pow_le_pow_right pos a1
  have high : n≤n^a*n^a := r.trans (Nat.le_mul_of_pos_right _ p)
  have y := Nat.mul_le_mul_left (3*k+20) high
  rw [tail,nativePackedTailCost,packedReplayCost,macroBound,coef,Nat.mul_comm 2 a,
    Nat.pow_mul,Nat.pow_two]
  nlinarith

theorem ticket {c r : ℕ} (l : r≤c*n^(2*a)) (b : 32000000*c^2≤n) :
    32000000*n^2*r^2 ≤ n^(4*a+3) := by
  calc
    _ ≤ 32000000*n^2*(c*n^(2*a))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = 32000000*c^2 * n^(4*a+2) := by
      rw [Nat.mul_pow,←Nat.pow_mul,show 2*a*2=4*a by omega,Nat.pow_add n (4*a)];ring
    _ ≤ n*n^(4*a+2) := Nat.mul_le_mul_right _ b
    _ = _ := by rw [Nat.mul_comm,Nat.pow_succ n (4*a+2)]

end
end KnotRoundTrip.Next.Shore.Stretch
