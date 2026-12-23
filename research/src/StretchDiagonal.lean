import StretchWindow
import ClipPrice

/-! An unconditional almost-every-length diagonal lower bound for
the modified language. One short execution, not a black-box cost
comparison, determines membership in the opposite direction. -/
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

open PNPBlueprint.FixedAlternation.NativeSafety (uniformCompactLanguage_sound
  actualMeteredPhaseWord actualPhaseCanonical_checks uniformCompactDomain_own)
variable {H t : ℕ} {c : Cfg k D.Q}

theorem span_exact (D : TM k) (pad : ℕ) :
    (pack D pad).d=2^(2*(page D pad).length+2) :=
  congrArg (fun x => 2^x)
    (Coast.Native.original_width (total:=total D pad) _ (Coast.Native.room (fixedNativeDesc D))).2.1

theorem inverse {f : Cfg 1 (fixedNativeDesc D).toTM.Q}
    (p : (fixedNativeDesc D).toTM.reachesIn H (rawCompilerCheckpoint D (suffix pad)) f)
    (halt : (fixedNativeDesc D).toTM.halted f)
    (a : H≤(pack D pad).d) (u : 32000000*(page D pad).length^2*(H+1)^2≤L^3) :
    page D pad∈atSize L ↔ f.output.cells 1≠Γ.one := by
  constructor
  · intro v e
    obtain ⟨w,r⟩ := actualPhaseCanonical_checks D
    exact uniformCompactLanguage_sound D 2 pad H actualMeteredPhaseWord
      (Polynomial.C (L^3)) w r (by decide) f p halt e a v
  intro no
  obtain ⟨u₁,u₂⟩ := fields D pad
  have neg : Negative (pack D pad).D (pack D pad).w (pack D pad).d (pack D pad).cfg :=
    ⟨u₁,u₂,H,f,p,halt,no⟩
  have pos : 0<(page D pad).length := by rw [page,selfPacket,pair_length];omega
  obtain ⟨C,h,b⟩ := Clip.allowed (P:=pack D pad) neg p halt a (time_level _ _) pos u
  refine (exact _ _).mpr ⟨uniformCompactDomain_own _ _,C.encode,b,fun r _ =>
    (applies _ _ _).mpr ⟨uniformCompactDomain_own _ _,?_⟩⟩
  exact (worker _ _ _ _).trans (congrArg (fun v => [v]) (h.2 r))

theorem flip (b : ample K k (page D pad).length) (l : t≤window K (page D pad).length)
    (d : D.reachesIn t (D.initCfg (page D pad)) c) (h : D.halted c) :
    page D pad∈target K ↔ c.output.cells 1≠Γ.one := by
  obtain ⟨H,f,g,u,v,e⟩ := after_prep d h
  have w := f.trans (short b l)
  have s : H≤(pack D pad).d := by rw [span_exact];exact w.trans (contains b.1 _)
  have pos : 0<extent K (page D pad).length := by unfold extent;omega
  rw [packet]
  exact (inverse u v s (Clip.under w pos b.2.1)).trans (not_congr e)

theorem lower (p : 0<K) {T : ℕ → ℕ} (d : D.DecidesInTime (target K) T) :
    ∃ n₀, ∀ n≥n₀, ∃ pad, (page D pad).length=n ∧
      ∃ c t, window K n<t ∧ t≤T n ∧
        D.reachesIn t (D.initCfg (page D pad)) c ∧ D.halted c := by
  obtain ⟨a,h⟩ := layers D
  obtain ⟨b,g⟩ := eventually p k
  refine ⟨max a b,fun n x => ?_⟩
  obtain ⟨q,r⟩ := max_le_iff.mp x
  obtain ⟨pad,e⟩ := h n q
  subst n
  obtain ⟨c,t,l,u,v,y,j⟩ := d (page D pad)
  refine ⟨pad,rfl,c,t,lt_of_not_ge ?_,l,u,v⟩
  intro i
  have k := flip (g _ r) i u v
  have bad : page D pad∉target K := fun z => k.mp z (y z)
  exact bad (k.mpr (fun z => Γ.noConfusion ((j bad).symm.trans z)))

theorem superpolynomial (p : 0<K) : target K∉Complexity.P := by
  intro h
  obtain ⟨a,k,D,T,d,t⟩ := Set.mem_iUnion.mp h
  obtain ⟨r,v⟩ := Complexity.BigO.pow_polynomial_bound t
  obtain ⟨u,b⟩ := dominates (show 0<3*K by omega) (show PolyBound T from ⟨r,v⟩)
  obtain ⟨l,e⟩ := lower p d
  obtain ⟨_,_,_,_,slow,fast,_⟩ := e (max u l) (le_max_right _ _)
  exact (not_lt.mpr (fast.trans (b _ (le_max_left _ _)))) slow

end
end KnotRoundTrip.Next.Shore.Stretch
