import FeedbackLong
import FeedbackParallel
import ThirdChoice

/-! An unconditional foil at the original raw checker. A fixed machine that scans out and back and writes ONE has negative self packets with every short batch satisfiable. This machine is wrong on those inputs. No uniform algorithm for finding a row from all short codes is presumed here. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

open CoastlineQ.Own
theorem responses (e : eligible p) (u : reserve p S) :
    ∃ a d, Legal p S a d := by
  have pick (r : W) : ∃ c, r.length=Shore.width p → agrees p c (r::S) := by
    by_cases g : r.length=Shore.width p
    · obtain ⟨c,t,k⟩ := e.2.2 (r::S).toFinset ((List.toFinset_card_le _).trans u.2)
      exact ⟨c,fun _ => ⟨t,fun z q => (Shore.applies ..).mpr
        ⟨e.1,k z (List.mem_toFinset.mpr q)⟩⟩⟩
    exact ⟨[],fun h => (g h).elim⟩
  have lose (c : W) :
      ∃ y : W, c.length≤p.length^3 → y.length=Shore.width p ∧ ¬demand p c y := by
    by_cases g : c.length≤p.length^3
    · have bad : ¬Coast.Good Shore.body Shore.width p c :=
        fun h => e.2.1 ((Shore.original ..).mpr ⟨e.1,c,g,h⟩)
      unfold Coast.Good at bad
      push Not at bad
      obtain ⟨r,v,b⟩ := bad
      exact ⟨r,fun _ => ⟨v,b⟩⟩
    exact ⟨[],fun h => (g h).elim⟩
  choose a grow using pick
  choose b cut using lose
  exact ⟨a,b,grow,cut⟩

namespace Example
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety
open CoastlineQ.Cross (yesTM)
abbrev source : TM 0 := Elevator.Third.Walk.wrap yesTM
theorem physical (x : W) :
    ∃ y, source.reachesIn (2*x.length+4+2) (source.initCfg x) y ∧
      source.halted y ∧ y.output.cells 1=Γ.one := by
  obtain ⟨path,s,b⟩ := Elevator.Third.Reader.finish x (p:=0) (r:=1) (by decide)
  rw [CoastlineQ.Cross.always] at b
  exact ⟨_,Elevator.Third.Walk.resume yesTM path,congrArg Sum.inr s,b⟩

theorem counter {pad : ℕ} (k : 1024≤(Shore.page source pad).length)
    (cert : ∀ t c, t≤(Shore.page source pad).length^2 →
      source.reachesIn t (source.initCfg (Shore.page source pad)) c → source.halted c →
      (Shore.page source pad∈Shore.Q ↔ c.output.cells 1=Γ.one) → Shore.real source pad) :
    eligible (Shore.page source pad) ∧ ¬Shore.real source pad := by
  let x := Shore.page source pad
  obtain ⟨y,r,h,b⟩ := physical x
  have fast : 2*x.length+4+2≤x.length^2 := by
    change 1024≤x.length at k
    nlinarith
  have no : x∉Shore.Q := fun p => Shore.no (cert _ _ fast r h (iff_of_true p b)) p
  have all := Slice.early (pad:=pad) source k r h (by change x.length≤2*x.length+4+2;omega)
  refine ⟨⟨uniformCompactDomain_own ..,no,all⟩,?_⟩
  intro real
  obtain ⟨t,f,_,u,v,g⟩ := real
  obtain ⟨s,l,cf,e,d,a,_⟩ := nativePackedCompiler_run source (machine source)
    (Shore.suffix pad) r h
  have same := Truth.unique u e v d
  exact no (g.mpr (by rw [same]; exact a.mpr b))

theorem arbitrary :
    ∃ H, ∀ pad≥H, let p := Shore.page source pad
      eligible p ∧ ¬Shore.real source pad ∧
      ∀ S : List W, reserve p S → ∃ a d, Legal p S a d := by
  obtain ⟨H,h⟩ := Qualify.local_run source
  refine ⟨max H (2^1024),fun pad l => ?_⟩
  have big : 1024<(PNPBlueprint.FixedAlternation.selfPadded
      (PNPBlueprint.FixedAlternation.nativePackedCompilerTM source) pad).length.size := by
    apply Nat.lt_size.mpr
    simp only [PNPBlueprint.FixedAlternation.selfPadded,List.length_append,List.length_replicate]
    omega
  have k : 1024≤(Shore.page source pad).length := by
    rw [Shore.page,PNPBlueprint.FixedAlternation.selfPacket,pair_length,Nat.size_eq_bits_len];omega
  obtain ⟨p,q⟩ := counter k (h _ (by omega))
  exact ⟨p,q,fun _ => responses p⟩
end Example

end Native

end
end KnotRoundTrip.Next.Feedback
