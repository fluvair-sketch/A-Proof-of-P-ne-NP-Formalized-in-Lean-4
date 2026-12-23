import OwnSweepGather
import OwnSweepPath

/-! One old letter at each position. The single tape is selected
before any sequence of affordable observers. Outside the interval
it is blank. The source segment need not start at a reachable frame. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewCell viewMeta NativeFits query extendAddr)
open Quant Backward AllBack
open scoped Classical
noncomputable section

variable {j n b B Z H k i : ℕ} (A : TM j) (u : (machine A).toTM.Q)
  (x : Qualified A)

def point (i : ℕ) (g : Γ) (S : Set Bits) (Z : ℕ) := facts (packet A x) S (Z-i)
  (metaAt A u i) addr (old ((family A).packet x) g)

structure TapeChoice (Z H b : ℕ) (g : ℕ → Γ) : Prop where
  marks : ∀ i≤H, g i=Γ.start ↔ i=0
  empty : ∀ i, H < i → g i=Γ.blank
  together : ∀ i≤H, point A u x i (g i) (jointly (packet A x) b) Z

theorem local_choice {D : RawCircuit} (go : u≠(machine A).toTM.qhalt)
    (admit : KeptAll A u x.val Z H B)
    (base : candidate (packet A x) D) (short : D.length≤k*((packet A x).w+1))
    (budget : (rate k factor 0*total (length A x) b b)^2≤B) (small : i≤H) :
    ∃ g, lawful i g ∧ point A u x i g (jointly (packet A x) b) Z := by
  apply exchange (P:=packet A x) (t:=Z-i) (m:=metaAt A u i) (a:=addr)
    (old ((family A).packet x)) (lawful i) base short (Size.clock A x) budget
  intro C ok low
  have compat := Contest.compatible A x.val (x:=x) rfl
  have y := choices A u go admit C (by rw [←compat];exact ok) low small
  unfold possible facts at y
  rw [show (Select.packet A x.val).w=(packet A x).w from (congrArg Packet.w compat).symm] at y
  exact y

theorem select {D : RawCircuit} (go : u≠(machine A).toTM.qhalt)
    (admit : KeptAll A u x.val Z H B)
    (base : candidate (packet A x) D) (short : D.length≤k*((packet A x).w+1))
    (budget : (rate k factor 0*total (length A x) b b)^2≤B) :
    ∃ g, TapeChoice A u x Z H b g := by
  have pick (i : ℕ) : ∃ g,
      (i≤H → lawful i g ∧ point A u x i g (jointly (packet A x) b) Z) ∧ (H < i → g=Γ.blank) := by
    rcases le_or_gt i H with h|h
    · obtain ⟨g,valid⟩ := local_choice A u x go admit base short budget h
      exact ⟨g,fun _ => valid,fun off => (h.not_gt off).elim⟩
    exact ⟨Γ.blank,fun l => (h.not_ge l).elim,fun _ => rfl⟩
  choose g ok using pick
  exact ⟨g,fun i h => ((ok i).1 h).1,fun i => (ok i).2,fun i h => ((ok i).1 h).2⟩

theorem marker (g : ℕ → Γ) (p : TapeChoice A u x Z H b g) (small : i≤H) :
    key A u (length A x) (Z-i) i ∈ jointly (packet A x) b := by
  have edge := p.together i small
  have seen := edge (.inl 0) (.inl 1) (by simp [extendAddr,addr,Tickets.two])
  have a : Tickets.two (addr 0) (addr 1)=addr := by funext j;fin_cases j <;> rfl
  have e : Tickets.two Γ.start Γ.start=ink := by funext j;fin_cases j <;> rfl
  change query (packet A x).D (packet A x).w (Z-i) (metaAt A u i)
    (Tickets.two (addr 0) (addr 1)) (Tickets.two Γ.start Γ.start)∈_ at seen
  rw [a,e] at seen
  exact seen

theorem individually (g : ℕ → Γ) (p : TapeChoice A u x Z H b g)
    (small : i≤H) (C : RawCircuit) (ok : candidate (packet A x) C) (size : tally C≤b) :
    point A u x i (g i) (allowed C) Z := by
  intro l r ne
  exact p.together i small l r ne C ok size

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.select
#print axioms CoastlineQ.Own.Sweep.marker
#print axioms CoastlineQ.Own.Sweep.individually
