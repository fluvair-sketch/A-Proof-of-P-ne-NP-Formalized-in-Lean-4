import Complexitylib.Classes.Hierarchy
import Complexitylib.Encoding.Pairing
import Mathlib.Data.Nat.Bits

namespace PNPBlueprint.FixedAlternation
open Complexity

noncomputable def selfDesc (M : TM 1) : List Bool :=
  encodeDesc (TM.descOfTM M)

noncomputable def selfPadded (M : TM 1) (pad : Nat) : List Bool :=
  selfDesc M ++ List.replicate pad false

noncomputable def selfPacket (M : TM 1) (pad : Nat) : List Bool :=
  let n := (selfPadded M pad).length
  Complexity.pair (selfDesc M) n.bits

/-- Actual one-tape halting computation, with exact affirmative output. -/
def PacketRunAt (Q : Language) (g : Nat → Nat) (M : TM 1) (pad : Nat) : Prop :=
  let x := selfPadded M pad
  ∃ (t : Nat) (c : Cfg 1 M.Q),
    t ≤ g x.length ∧ M.reachesIn t (M.initCfg x) c ∧ M.halted c ∧
      (selfPacket M pad ∈ Q ↔ c.output.cells 1 = Γ.one)

/-- Physical bounds on all reached work-head positions on each sufficiently
padded own description. The true input and output are not work tapes. -/
def SmallOwnWork (M : TM 1) : Prop :=
  ∃ a B N : Nat, 1 ≤ a ∧ 0 < B ∧
    ∀ pad ≥ N, ∀ s (c : Cfg 1 M.Q),
      M.reachesIn s (M.initCfg (selfPadded M pad)) c →
      (c.work 0).head ≤ B * ((selfPadded M pad).length.size + 1)^a

/-- Implementable conditional supplied by a direct one-work wrapper; there
is no promise about runs on inputs that are not its own padded code. -/
def OwnPacketWrapper (Q : Language) (g : Nat → Nat) : Prop :=
  ∃ M : TM 1, SmallOwnWork M ∧
    ∃ N, ∀ pad ≥ N, PacketRunAt Q g M pad

def SmallOwnAgreement (Q : Language) (clk : TM 8) : Prop :=
  ∀ M : TM 1, SmallOwnWork M → ∀ cutoff : Nat, ∃ pad ≥ cutoff,
    (selfPacket M pad ∈ Q ↔ selfPadded M pad ∈ TM.diagLang clk)

/-- Native prefix decode and exact step-count/bit transport. -/
theorem selfPadded_flip {Q : Language} {g : Nat → Nat} {M : TM 1}
    {pad C : Nat} {clk : TM 8} (hclk : TM.ClockWitness clk C g)
    (hRun : PacketRunAt Q g M pad) :
    selfPadded M pad ∈ TM.diagLang clk ↔ selfPacket M pad ∉ Q := by
  obtain ⟨t,c,ht,hr,hh,hbit⟩ := hRun
  let x := selfPadded M pad
  have hwf := TM.descOfTM_wf M
  have hterm : TM.UTMBody.TerminatedRegion x :=
    TM.UTMBody.terminatedRegion_encodeDesc hwf
      (TM.UTMBody.descOfTM_entries_ne_nil M) (List.replicate pad false)
  have hd : decodeDesc x = TM.descOfTM M := by
    change decodeDesc (encodeDesc (TM.descOfTM M) ++ List.replicate pad false) = _
    exact decodeDesc_encodeDesc_append hwf (List.replicate pad false)
  have general (d : TMDesc) (he : decodeDesc x = d)
      (cf : Cfg 1 d.toTM.Q)
      (hx : d.toTM.reachesIn t (d.toTM.initCfg x) cf)
      (hy : d.toTM.halted cf) :
      x ∈ TM.diagLang clk ↔ cf.output.cells 1 ≠ Γ.one := by
    subst d
    exact TM.diagTM_flips clk C g hclk x hterm t cf ht hx hy
  have hr' : M.descOfTM.toTM.reachesIn t (M.descOfTM.toTM.initCfg x) (M.descCfg c) := by
    rw [← TM.descOfTM_initCfg]
    exact M.descOfTM_reachesIn hr
  have hflip : selfPadded M pad ∈ TM.diagLang clk ↔ c.output.cells 1 ≠ Γ.one :=
    general (TM.descOfTM M) hd (M.descCfg c) hr' ((M.descOfTM_halted c).2 hh)
  exact hflip.trans (not_congr hbit.symm)

theorem ownPacketWrapper_incompatible {Q : Language} {g : Nat → Nat} {C : Nat}
    {clk : TM 8} (hclk : TM.ClockWitness clk C g)
    (hWrap : OwnPacketWrapper Q g)
    (hAgree : SmallOwnAgreement Q clk) : False := by
  obtain ⟨M, hSmall, N, hRun⟩ := hWrap
  obtain ⟨pad,hN,ha⟩ := hAgree M hSmall N
  have hn := ha.trans (selfPadded_flip hclk (hRun pad hN))
  exact (fun h => hn.mp h h) (hn.mpr (fun h => hn.mp h h))

/-- The clock and Q are each chosen once. The first premise is supplied
by fixed-prefix collapse; the second is only the direct-wrapper obligation. -/
theorem singleClockShortPacket_P_ne_NP {Q : Language} {g : Nat → Nat} {C : Nat}
    {clk : TM 8} (hclk : TM.ClockWitness clk C g)
    (hPacket : P = NP → Q ∈ P)
    (hCompile : Q ∈ P → OwnPacketWrapper Q g)
    (hAgree : SmallOwnAgreement Q clk) : P ≠ NP := by
  intro he
  exact ownPacketWrapper_incompatible hclk (hCompile (hPacket he)) hAgree

#print axioms selfPadded_flip
#print axioms ownPacketWrapper_incompatible
#print axioms singleClockShortPacket_P_ne_NP
end PNPBlueprint.FixedAlternation
