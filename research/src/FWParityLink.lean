import FWParityEnd
import FWParityGraph

/-! Use the actual terminal refusal table as the base in the four
    Chapter 5 tests. Do not assume a transfer from the answer to its
    own masked product trace. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open BarrierRoundTrip
open GateSelf OrthCore
open scoped Classical
noncomputable section
variable {p r j z : Bits} {A : List Bits} {g R : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ}

def asField (f : Bool → Bool → Bool) (x : OrthCore.Word) : GateSelf.F :=
  Mask.bit (f (decide (x 0≠0)) (decide (x 1≠0)))

theorem actualBase {f : Bool → Bool → Bool} (h : ∀ x y, f x y=(x && y)) :
    asField f = OrthCore.base := by
  funext x
  rw [asField,h,OrthCore.base]
  exact (by decide : ∀ a b : ZMod 2,
    Mask.bit (decide (a≠0) && decide (b≠0))=a*b) _ _

def err (C : Prog m) (f : Bool → Bool → Bool) (i : Fin 4) :=
  let u := OrthCore.row C.alpha i
  (asField f u.1 + ∑ j, u.2.2 j * C.trace (OrthCore.swap u) j) - (label C).out u

theorem odd_check (C : Prog m) {f : Bool → Bool → Bool}
    (h : ∀ x y, f x y=(x && y)) : (∑ i, err C f i)=1 := by
  simp only [err,actualBase h]
  exact OrthCore.odd_errors C.trace C.low C.alpha

def single : Prog 1 := ⟨fun u _ => OrthCore.base u.1,0,fun _ => 1⟩

theorem ordered : CausalPair.Ordered single := by
  intro i
  refine ⟨Net.src (Fin.castAdd 1 (Fin.castAdd 2 (0 : Fin 2))),
    Net.src (Fin.castAdd 1 (Fin.castAdd 2 (1 : Fin 2))),0,0,
    fun _ _ => ⟨rfl,rfl⟩,fun u => ?_⟩
  have bit (i : Fin 2) : readout single.trace
      (Net.src (Fin.castAdd 1 (Fin.castAdd 2 i))) 0 u = u.1 i := by
    simp [readout,data]
  rw [bit 0,bit 1]
  rfl

theorem delivered (h : event R g gate p A r j z M U) :
    let f := signal R gate p A r j z
    asField f = OrthCore.base ∧ CausalPair.Ordered single ∧
    (∀ u, (label single).out u=asField f u.1) ∧
    (∀ n, ∀ C : Prog n, (∑ i, err C f i)=1) ∧
    (∀ x y, cost R g gate p A r j z x y=1) := by
  intro f
  refine ⟨actualBase h.1,ordered,fun u => ?_,fun _ C => odd_check C h.1,h.2.2.1⟩
  rw [show asField f = OrthCore.base from actualBase h.1]
  simp [label,single,readout,Wire.eval]

/-- Even a single XOR cancellation would be enough. A true refusal on
    the dead joint request cannot be the reason for a price of three. -/
theorem cancellation_gap (C : Prog m) (built : ∀ u, Thread.Built u (g u))
    (red : Reduction R) (ok : ∀ u, Plain.sound u (g u) (gate u))
    (w : Window p A r j z) (stop : ¬joint p A r j)
    (cancel : (∑ i, err C (signal R gate p A r j z) i)=0) :
    ∃ x y, (x && y)=false ∧ signal R gate p A r j z x y=true ∧
      3≤cost R g gate p A r j z x y := by
  by_contra! all
  have act (x y : Bool) : signal R gate p A r j z x y=(x && y) := by
    let u := query R p A r j z x y
    have live : Stars.live (g u) (Endgame.root u) ↔ (x && y)=false :=
      (Plain.zero_live (built u)).trans ((red _ _ (w.wide x y)).trans
        ((w.truth x y).trans (or_iff_left stop)))
    cases bit : x && y
    · apply Bool.eq_false_iff.mpr
      intro hit
      exact (all x y bit hit).not_ge (Endgame.actual_price (built u) (live.mpr bit) hit)
    apply Bool.eq_true_of_not_eq_false
    intro yes
    exact Bool.false_ne_true ((live.mp (ok _ _ (Endgame.root_valid u) yes)).symm.trans bit)
  exact zero_ne_one (cancel.symm.trans (odd_check C act))

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.actualBase
#print axioms FinalWeave.Parity.odd_check
#print axioms FinalWeave.Parity.ordered
#print axioms FinalWeave.Parity.delivered
#print axioms FinalWeave.Parity.cancellation_gap
