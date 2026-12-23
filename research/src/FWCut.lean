import OriginMask
import OriginBridge

/-! Exact deletion dual of the native INIT / nonhalting KEEP closure.
O ranges over the actual tested pairs. No change of the packet checker. -/
namespace CoastlineQ.Own.WeaveCut
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced allowed view)
open _root_.CoastlineQ.Own.Origin (stable H back out oldAddr remove)
open scoped Classical
noncomputable section
variable {P : Packet} {A : Set Bits} {D : Finset Bits}

def anchor (P : Packet) (D : Finset Bits) : Prop :=
  ∀ (r : Bits) (a : Addr), r ∈ Stop.positive P →
    decodeTrialBits (k:=2) P.w P.state r = some (.initial a) →
    distinctB a = true →
    query P.D P.w 0 (viewMeta P.cfg) a (Staged.initial P a) ∉ D

def hit (P : Packet) (D : Finset Bits) (t : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : Old) :=
  ∃ O, ∃ h : O ∈ omittedPairs 2,
    distinctB (oldAddr m a (keepSelector O h)) = true ∧
    back P t m a v (keepSelector O h) ∈ D

/-- For every derivation of a deleted conclusion that used to be live,
only ONE old premise has to be cut. It can vary with the entire row. -/
def covers (P : Packet) (A : Set Bits) (D : Finset Bits) :=
  ∀ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
    r ∈ Stop.positive P →
    decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) →
    Staged.active P t m a v → prior (view P A) t m a v = true →
    out P t m a v ∈ D → hit P D t m a v

theorem prior_iff {t : ℕ} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
    (old : prior (view P A) t m a v = true) :
    prior (view P (remove A D)) t m a v = true ↔ ¬hit P D t m a v := by
  rw [prior,testAllKeep_iff] at old ⊢
  constructor
  · rintro ok ⟨O,h,dist,del⟩
    have q := ok O h
    dsimp only at q
    unfold oldAddr at dist
    rw [ite_eq_left dist] at q
    exact ((Backward.see _ _ _ _ _ _).mp q).2 del
  · intro safe O h
    have q := old O h
    dsimp only at q ⊢
    split
    · rename_i ne
      rw [ite_eq_left ne] at q
      exact (Backward.see _ _ _ _ _ _).mpr
        ⟨(Backward.see _ _ _ _ _ _).mp q,fun del => safe ⟨O,h,ne,del⟩⟩
    · rfl

theorem exact_cut (base : stable P A) :
    stable P (remove A D) ↔ anchor P D ∧ covers P A D := by
  constructor
  · intro good
    constructor
    · intro r a ok dec dist
      exact (good (Forced.seed r a ok dec dist)).2
    · intro r t m a v ok dec act prev del
      by_contra no
      exact (good (Forced.step r t m a v ok dec act
        ((prior_iff prev).mpr no))).2 del
  · rintro ⟨initial,stop⟩ z fresh
    have inc : remove A D ⊆ A := fun _ h => h.1
    refine ⟨base (Origin.mono P inc fresh),?_⟩
    change Forced P (remove A D) z at fresh
    cases fresh with
    | seed r a ok dec dist => exact initial r a ok dec dist
    | step r t m a v ok dec act old =>
      have prev : prior (view P A) t m a v=true :=
        Origin.change_prior old (fun _ _ h => h.1)
      exact fun del => (prior_iff prev).mp old (stop r t m a v ok dec act prev del)

/-- D can be implemented by a shared circuit with a published charge.
This is an upper bound for a particular description, not a lower bound
on the description of every equivalent implementation. -/
theorem compile_cut {C : RawCircuit} (start : candidate P C)
    (len : ∀ z ∈ D, z.length=width P.w) (init : anchor P D)
    (cv : covers P (allowed C) D) :
    ∃ G : RawCircuit, candidate P G ∧ G.encode.length ≤ Origin.deletionCost P C D.card ∧
      ∀ z : Bits, z.length=width P.w → (z∈allowed G ↔ z∈remove (allowed C) D) :=
  Origin.compile start.1 len ((exact_cut (Origin.law start)).mpr ⟨init,cv⟩)

variable {j : ℕ} {M : TM j} {x : Qualified M} {t B : ℕ}

theorem blocked {C : RawCircuit} (lock : Lock M x t B)
    (start : candidate (packet M x) C)
    (len : ∀ z ∈ D, z.length=width (packet M x).w)
    (target : Origin.fake M x t ∈ D)
    (init : anchor (packet M x) D)
    (cv : covers (packet M x) (allowed C) D) :
    B < penalty (length M x) (Origin.deletionCost (packet M x) C D.card) := by
  obtain ⟨G,ok,price,exactG⟩ := compile_cut start len init cv
  by_contra! low
  have cheap : penalty (length M x) G.encode.length ≤ B := by
    unfold penalty at low ⊢
    omega
  have yes : Origin.fake M x t ∈ allowed G := lock.pair G ok cheap
  exact ((exactG _ (Origin.dim M x t)).mp yes).2 target

end
end CoastlineQ.Own.WeaveCut
#print axioms CoastlineQ.Own.WeaveCut.prior_iff
#print axioms CoastlineQ.Own.WeaveCut.exact_cut
#print axioms CoastlineQ.Own.WeaveCut.compile_cut
#print axioms CoastlineQ.Own.WeaveCut.blocked
