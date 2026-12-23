import FWPinMax
import FWGatePolicy
import FWBlindCorner

/-! A single public safe gate at every scale of the equality family.
    The same program, not a growing lookup table, works for all E.
    It may have large price on other inputs. -/
namespace FinalWeave.Uniform
open Complexity BarrierRoundTrip
open FinalWeave.Paid FinalWeave.Mask
open PNP.Replay
open CoastlineQ.Own.Cube.OriginCut.Pairs (Input)
open CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary (code)
open Stars (W)
open scoped Classical
noncomputable section
variable {E q b : ℕ} {g : W → W}

def reader : W → W → Bool := Policy.gate (Policy.menu PinMax.choose)

theorem public_reader : Thread.Public reader :=
  Policy.public_gate _ (Policy.menu_fast (fun fast len => PinMax.choose_fp fast len))

theorem reliable (built : ∀ x, Thread.Built x (g x)) :
    ∀ x, Plain.sound x (g x) (reader x) := Policy.safe built _

theorem all_scales (built : ∀ x, Thread.Built x (g x)) (i j : Input E) :
    Plain.price (code i j) (g (code i j)) (reader (code i j)) = 1 :=
  Policy.exact_gate (built _) (c:=PinMax.choose) (fun _ hit => PinMax.maximum hit)

theorem equality (i j : Input E) : Angle.refuse reader i j=false ↔ i=j := by
  obtain ⟨g,_,built⟩ := Thread.build
  have p : Shores.repeated (code i j) false ∈ Thread.ports (code i j) :=
    Thread.allowed.mpr List.length_replicate
  have active := (Plain.zero_live (built _)).trans (Angle.typed i j)
  exact ⟨fun h => active.mp (reliable built _ _ p h),
    fun h => (Plain.cheapest (built _) _).mp (all_scales built i j) _ p (active.mpr h)⟩

theorem forced_answer {d : W → W → Bool} (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x)) (i j : Input E)
    (low : Angle.charge g d i < 3) :
    Angle.refuse d i j=Angle.refuse reader i j := by
  by_cases eq : i=j
  · subst j
    exact (Bool.eq_false_iff.mpr (fun no => low.not_ge (Angle.gap built i no))).trans
      ((equality i i).mpr rfl).symm
  rw [Angle.negative built safe _ _ eq,Angle.negative built (reliable built) _ _ eq]

theorem no_transfer (wide : 3≤E) (small : b<E) (tag : Input E → Input b)
    (e : Input E ≃ Slot E) (u : Book E) (prec : 4*E≤q)
    (ok : Accurate u q) (low : u.total q ≤ q*2^E) :
    ∃ x z : Input E, ∃ v, Corner u tag e x z v ∧ value e reader x z v=1 := by
  obtain ⟨g,_,built⟩ := Thread.build
  obtain ⟨x,z,v,c⟩ := corner_exists wide small tag e u prec ok low
  have fee : Angle.charge g reader x < 3 := by
    rw [Angle.charge,all_scales built x x]; decide
  exact ⟨x,z,v,c,(diagnostic c built (reliable built)).2.2.2 fee⟩

/-- An alleged obstruction based on these answers alone would also have
    to exclude a concrete public sound program. -/
theorem together (built : ∀ x, Thread.Built x (g x)) :
    ∃ d : W → W → Bool, Thread.Public d ∧ (∀ x, Plain.sound x (g x) (d x)) ∧
      (∀ E, ∀ i j : Input E, Plain.price (code i j) (g (code i j)) (d (code i j))=1) ∧
      ∀ E b q, 3≤E → b<E → ∀ (tag : Input E → Input b) (e : Input E ≃ Slot E)
        (u : Book E), 4*E≤q → Accurate u q → u.total q ≤ q*2^E → ¬preserves u tag e d := by
  refine ⟨reader,public_reader,reliable built,fun _ i j => all_scales built i j,?_⟩
  intro E b q wide small tag e u bits ok low keep
  obtain ⟨x,z,v,c,one⟩ := no_transfer wide small tag e u bits ok low
  have zero := keep x z c.1 v c.2.1 c.2.2.1
  exact zero_ne_one (zero.symm.trans one)

end
end FinalWeave.Uniform
#print axioms FinalWeave.Uniform.public_reader
#print axioms FinalWeave.Uniform.all_scales
#print axioms FinalWeave.Uniform.forced_answer
#print axioms FinalWeave.Uniform.together
