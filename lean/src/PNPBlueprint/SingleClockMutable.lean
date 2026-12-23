import PNPBlueprint.SingleClockShortPacket

namespace PNPBlueprint.FixedAlternation
open Complexity

/-- A genuine cap on both mutable physical tapes on the own-description
families. In particular the output tape cannot serve as a free work tape. -/
def SmallOwnMutable (M : TM 1) : Prop :=
  ∃ a B N : Nat, 1 ≤ a ∧ 0 < B ∧
    ∀ pad ≥ N, ∀ s (c : Cfg 1 M.Q),
      M.reachesIn s (M.initCfg (selfPadded M pad)) c →
      let cap := B * ((selfPadded M pad).length.size + 1)^a
      (c.work 0).head ≤ cap ∧ c.output.head ≤ cap

theorem SmallOwnMutable.smallOwnWork {M : TM 1} (h : SmallOwnMutable M) :
    SmallOwnWork M := by
  obtain ⟨a,B,N,ha,hB,h⟩ := h
  exact ⟨a,B,N,ha,hB,fun p hp t c hr => (h p hp t c hr).1⟩

def OwnMutablePacketWrapper (Q : Language) (g : Nat → Nat) : Prop :=
  ∃ M : TM 1, SmallOwnMutable M ∧
    ∃ N, ∀ pad ≥ N, PacketRunAt Q g M pad

def SmallOwnMutableAgreement (Q : Language) (clk : TM 8) : Prop :=
  ∀ M : TM 1, SmallOwnMutable M → ∀ cutoff : Nat, ∃ pad ≥ cutoff,
    (selfPacket M pad ∈ Q ↔ selfPadded M pad ∈ TM.diagLang clk)

theorem ownMutablePacketWrapper_incompatible {Q : Language} {g : Nat → Nat} {C : Nat}
    {clk : TM 8} (hclk : TM.ClockWitness clk C g)
    (hWrap : OwnMutablePacketWrapper Q g)
    (hAgree : SmallOwnMutableAgreement Q clk) : False := by
  obtain ⟨M,hSmall,N,hRun⟩ := hWrap
  obtain ⟨pad,hN,ha⟩ := hAgree M hSmall N
  have hn := ha.trans (selfPadded_flip hclk (hRun pad hN))
  exact (fun h => hn.mp h h) (hn.mpr (fun h => hn.mp h h))

theorem singleClockShortMutablePacket_P_ne_NP {Q : Language} {g : Nat → Nat} {C : Nat}
    {clk : TM 8} (hclk : TM.ClockWitness clk C g)
    (hPacket : P = NP → Q ∈ P)
    (hCompile : Q ∈ P → OwnMutablePacketWrapper Q g)
    (hAgree : SmallOwnMutableAgreement Q clk) : P ≠ NP := by
  intro he
  exact ownMutablePacketWrapper_incompatible hclk (hCompile (hPacket he)) hAgree

#print axioms ownMutablePacketWrapper_incompatible
#print axioms singleClockShortMutablePacket_P_ne_NP
end PNPBlueprint.FixedAlternation
