import FWModBook

/-! Only the zero fibre needs to be tested. The xor of a composed
    challenge is a linear extension of the raw four-corner test. -/
namespace FinalWeave.Mask
open FinalWeave.Angle FinalWeave.Paid
open PNP.Replay
open CoastlineQ.Own.Cube.OriginCut
open BarrierRoundTrip
open Pairs (Input)
noncomputable section
open scoped Classical
variable {E q b : ℕ}
abbrev F := ZMod 2

def enumeration (E : ℕ) : Input E ≃ Slot E :=
  Fintype.equivOfCardEq (by simp [Input, Slot])

def mass (v : Vec E) := ∑ i, v i
def label (v : Vec E) := decide (mass v ≠ 0)
theorem mass_law (x y z : Vec E) (e : label x = label y) :
    label (x-y+z)=label z := by
  have same : mass x = mass y :=
    (by decide : ∀ a b : F, decide (a≠0)=decide (b≠0) → a=b) _ _ e
  have s : mass (x-y+z)=mass x-mass y+mass z := by
    simp only [mass,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [label,s,same,sub_self,zero_add];rfl

def pin (i : Slot E) : Vec E := fun k => if k=i then 1 else 0
def pair (e : Input E ≃ Slot E) (i j : Input E) := pin (e i) + pin (e j)

theorem pairs_ok (e : Input E ≃ Slot E) (i j : Input E) : label (pair e i j)=false := by
  have add : mass (pair e i j)=1+1 := by
    simp [mass, pair, pin,Finset.sum_add_distrib]
  rw [label, add]
  decide

def bit (x : Bool) : F := if x then 1 else 0
def coeff (e : Input E ≃ Slot E) (d : W → W → Bool) (x z : Input E)
    (k : Slot E) := bit (refuse d x (e.symm k) ^^ refuse d z (e.symm k))
def value (e : Input E ≃ Slot E) (d : W → W → Bool) (x z : Input E) : Vec E →+ F where
  toFun v := ∑ i, coeff e d x z i * v i
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]

theorem recorded (e : Input E ≃ Slot E) (d : W → W → Bool) (x z i j : Input E) :
    decide (value e d x z (pair e i j) ≠ 0)=square d x z i j := by
  have point (l : Input E) : value e d x z (pin (e l)) =
      bit (refuse d x l ^^ refuse d z l) := by
    simp [value,pin,coeff]
  rw [pair,map_add,point,point]
  exact (by decide : ∀ a b : Bool, decide (bit a + bit b ≠ 0)=(a ^^ b)) _ _

def blind (u : Book E) (v : Vec E) :=
  signal u.first v=0 ∨ signal u.second v=0

def preserves (u : Book E) (tag : Input E → Input b) (e : Input E ≃ Slot E)
    (d : W → W → Bool) :=
  ∀ x z, tag x=tag z → ∀ v, mass v=0 → blind u v → value e d x z v=0

theorem on_fibre {L : Type} [AddCommGroup L] (A : Vec E →+ L) (f : Vec E →+ F)
    (ok : ∀ v, mass v=0 → A v=0 → f v=0) :
    Resolves label A (fun v => decide (f v ≠ 0)) := by
  intro x y hx hy eq
  have x0 : mass x=0 := by simpa [label] using hx
  have y0 : mass y=0 := by simpa [label] using hy
  have e : mass (x-y)=0 := by
    rw [mass,show (∑ i, (x-y) i) = mass x-mass y from
      Finset.sum_sub_distrib x y,x0,y0,sub_self]
  have s := ok _ e (by rw [map_sub,eq,sub_self])
  rw [map_sub, sub_eq_zero] at s
  exact congrArg (fun z : F => decide (z≠0)) s

variable {g : W → W} {d : W → W → Bool}
theorem gate_or_mismatch (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x)) (wide : 3≤E) (small : b<E)
    (tag : Input E → Input b) (e : Input E ≃ Slot E)
    (u : Book E) (prec : 4*E≤q) (ok : Accurate u q) (low : u.total q ≤ q*2^E) :
    (∃ x : Input E, 3≤charge g d x) ∨
    ∃ x z : Input E, tag x=tag z ∧ ∃ v, mass v=0 ∧ blind u v ∧ value e d x z v≠0 := by
  by_cases keep : preserves u tag e d
  · have exactPay := le_antisymm low (total_lower u (by omega) prec ok)
    refine Or.inl (budget_fork built safe wide small tag _ _ label mass_law
      (book_cross u (by omega) prec ok exactPay) (pair e) (pairs_ok e) ?_)
    intro x z same
    exact ⟨_,recorded e d x z,
      on_fibre _ _ (fun v h n => keep x z same v h (.inl n)),
      on_fibre _ _ (fun v h n => keep x z same v h (.inr n))⟩
  unfold preserves at keep
  push Not at keep
  exact Or.inr keep

end
end FinalWeave.Mask
#print axioms FinalWeave.Mask.recorded
#print axioms FinalWeave.Mask.gate_or_mismatch
