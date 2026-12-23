import StretchPowers

/-! The original row checker admits a hierarchy of *polynomial*
budgets. Bounding all its decision exponents by one integer fails
unconditionally, even when the row checker stays fixed. -/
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
variable {a C₀ t : ℕ} {c : Cfg k D.Q} {T : ℕ → ℕ}

theorem eventually_fits (a C k : ℕ) :
    ∃ l, ∀ n≥l, 32000000*(coef k C)^2≤n ∧ coef k C*n^(2*a)≤2^(2*n+2) := by
  have b := (PolyBound.const (coef k C)).mul (PolyBound.id.pow (2*a))
  obtain ⟨u,v⟩ := dominates (K:=1) (by decide) b
  refine ⟨max (32000000*(coef k C)^2) u,fun n p => ?_⟩
  obtain ⟨r,g⟩ := max_le_iff.mp p
  exact ⟨r,(v n g).trans (Nat.pow_le_pow_right (by decide)
    (show n/1≤2*n+2 by omega))⟩

def amplePower (k C a n : ℕ) :=
  1≤n ∧ 32000000*(coef k C)^2≤n ∧ coef k C*n^(2*a)≤2^(2*n+2)
theorem reverse_at (e : 1≤a) (p : amplePower k C₀ a (page D pad).length)
    (l : t≤C₀*(page D pad).length^a)
    (d : D.reachesIn t (D.initCfg (page D pad)) c) (h : D.halted c) :
    page D pad∈series (4*a+3) ↔ c.output.cells 1≠Γ.one := by
  have u := run_bill k p.1 e l
  have cap : tail k (page D pad).length t≤(pack D pad).d := by
    rw [span_exact];exact (Nat.le_succ _).trans (u.trans p.2.2)
  exact reversal cap (ticket u p.2.1) d h

theorem margins (D : TM k) (a C : ℕ) :
    ∃ r, ∀ n≥r, ∃ pad, (page D pad).length=n ∧ amplePower k C a n := by
  obtain ⟨q,h⟩ := layers D
  obtain ⟨v,t⟩ := eventually_fits a C k
  refine ⟨max q v+1,fun n l => ?_⟩
  obtain ⟨pad,g⟩ := h n (by omega)
  exact ⟨pad,g,by omega,t n (by omega)⟩
theorem slower (e : 1≤a) (d : D.DecidesInTime (series (4*a+3)) T) (C : ℕ) :
    ∃ r, ∀ n≥r, ∃ pad, (page D pad).length=n ∧
      ∃ c t, C*n^a<t ∧ t≤T n ∧ D.reachesIn t (D.initCfg (page D pad)) c ∧ D.halted c := by
  obtain ⟨r,v⟩ := margins D a C
  refine ⟨r,fun n p => ?_⟩
  obtain ⟨pad,q,u⟩ := v n p
  subst n
  obtain ⟨c,t,l,y,z,yes,no⟩ := d (page D pad)
  refine ⟨pad,rfl,c,t,lt_of_not_ge ?_,l,y,z⟩
  intro g
  have k := reverse_at e u g y z
  have bad : page D pad∉series (4*a+3) := fun v => k.mp v (yes v)
  exact bad (k.mpr (fun u => Γ.noConfusion ((no bad).symm.trans u)))

theorem strict (a : ℕ) (e : 1≤a) : series (4*a+3)∉DTIME (·^a) := by
  rintro ⟨k,D,T,d,u⟩
  obtain ⟨c,n,l⟩ := Complexity.BigO.exists_nat_bound u
  obtain ⟨r,v⟩ := slower e d c
  obtain ⟨_,_,_,_,bad,good,_⟩ := v (max r n) (le_max_left _ _)
  exact (not_lt.mpr (good.trans (l _ (le_max_right _ _)))) bad

theorem staircase :
    (∀ b, series b∈SigmaP 2) ∧
    (Complexity.P = NP → ∀ b, ∃ a, series b∈DTIME (·^a)) ∧
    ¬∃ a, ∀ b, series b∈DTIME (·^a) := by
  refine ⟨in_level,fun h b => Set.mem_iUnion.mp
    (show series b∈Complexity.P from compact_SigmaP_two_in_P_under_collapse h (in_level b)),?_⟩
  rintro ⟨a,v⟩
  obtain ⟨k,D,T,d,u⟩ := v (4*(a+1)+3)
  obtain ⟨C,n,l⟩ := Complexity.BigO.exists_nat_bound u
  obtain ⟨r,f⟩ := slower (a:=a+1) (by omega) d C
  let N := max r n+1
  obtain ⟨_,_,_,_,bad,good,_⟩ := f N (by unfold N;omega)
  have q : T N≤C*N^a := l _ (by unfold N;omega)
  have s : N^a≤N^(a+1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  exact (not_lt.mpr ((good.trans q).trans (Nat.mul_le_mul_left _ s))) bad

end
end KnotRoundTrip.Next.Shore.Stretch
