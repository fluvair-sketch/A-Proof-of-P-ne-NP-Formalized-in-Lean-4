import FWRetest

/-! Endgame at a fixed gate and the precise scope of the counterexample.
No implication from mere soundness to transfer is postulated. -/
namespace FinalWeave.Endgame
open Complexity BarrierRoundTrip
open FinalWeave.Paid FinalWeave.Mask
open PNP.Replay
open PNP.ArithmeticTransfer (Joint)
open PNP.Weaving (Supply)
open CoastlineQ.Own.Cube.OriginCut.Pairs (Input)
open CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary (code)
open Stars (W)
open scoped Classical
noncomputable section
abbrev Gate := W → W → Bool
variable {E q b n : ℕ} {s : Supply} {g : W → W} {d : Gate}

def Ready (g : W → W) (d : Gate) :=
  Thread.Public d ∧ ∀ x, Plain.sound x (g x) (d x)
def Restricted (g : W → W) (d : Gate) :=
  ∀ E, ∀ i j : Input E, Plain.price (code i j) (g (code i j)) (d (code i j))=1

/-- A universal gap proof cannot be confined to any of the equality
    boards, even when their width is chosen after the gate. -/
theorem pinned_escape (built : ∀ x, Thread.Built x (g x)) :
    Ready g Uniform.reader ∧ Restricted g Uniform.reader :=
  ⟨⟨Uniform.public_reader,Uniform.reliable built⟩,fun _ i j => Uniform.all_scales built i j⟩

/-- The two branches, with the observation premise explicitly exposed. -/
theorem gate_or_excess (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x)) (pos : 0<n) (small : b<3*n)
    (tag : Input (3*n) → Input b) (e : Input (3*n) ≃ Slot (3*n)) (u : Joint s n)
    (bits : 4*(3*n)≤q) (ok : u.precise q) (inheritance : preserves u.toBook tag e d) :
    (∃ x : Input (3*n), 3≤Angle.charge g d x) ∨ q*2^(3*n) < u.charge q := by
  by_cases low : u.charge q ≤ q*2^(3*n)
  · rcases gate_or_mismatch built safe (by omega) small tag e u.toBook bits ok low with
      hole | ⟨x,z,h,v,m,k,ne⟩
    · exact Or.inl hole
    exact (ne (inheritance x z h v m k)).elim
  exact Or.inr (lt_of_not_ge low)

/-- For any restricted gate the blind mask forces the opposite of the
    missing transfer, for every exact bill at every scale. -/
theorem obstruction (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x)) (cheap : Restricted g d)
    (wide : 3≤E) (small : b<E) (tag : Input E → Input b)
    (e : Input E ≃ Slot E) (u : Book E)
    (prec : 4*E≤q) (ok : Accurate u q) (low : u.total q ≤ q*2^E) :
    ∃ x z : Input E, ∃ v, Corner u tag e x z v ∧
      Stars.live (g (code x x)) (Shores.repeated (code x x) false) ∧
      Angle.refuse d x x=false ∧ value e d x z v=1 := by
  obtain ⟨x,z,v,c⟩ := corner_exists wide small tag e u prec ok low
  obtain ⟨active,_,_,one⟩ := diagnostic c built safe
  have p : Angle.charge g d x < 3 := by rw [Angle.charge,cheap]; decide
  exact ⟨x,z,v,c,active,Bool.eq_false_iff.mpr (fun m => p.not_ge (Angle.gap built x m)),one p⟩

def Tested (x : W) := ∃ E, ∃ i j : Input E, x=code i j
def ValidOn (g : W → W) (d : Gate) (S : Finset W) :=
  ∀ x, Tested x ∨ x∈S → Plain.price x (g x) (d x)=1

theorem with_extra (built : ∀ x, Thread.Built x (g x)) (S : Finset W) :
    ∃ d, Ready g d ∧ ValidOn g d S := by
  refine ⟨LocalGate.patch g S Uniform.reader,
    ⟨LocalGate.patch_public g S Uniform.public_reader,
     LocalGate.patch_sound S (Uniform.reliable built)⟩,?_⟩
  intro x hx
  by_cases mem : x∈S
  · exact LocalGate.patch_exact built S _ _ mem
  have same : LocalGate.patch g S Uniform.reader x = Uniform.reader x := by
    funext a
    rw [LocalGate.patch,ite_eq_right mem]
  rw [same]
  obtain ⟨_,i,j,rfl⟩ := hx.resolve_right mem
  exact Uniform.all_scales built i j

def coincides (d r : Gate) (S : Finset W) :=
  ∀ x, Tested x ∨ x∈S → ∀ a ∈ Thread.ports x, d x a=r x a

def ideal (g : W → W) : Gate := fun x => Thread.marked (g x)

theorem finite_extension (built : ∀ x, Thread.Built x (g x)) (S : Finset W) :
    ∃ d, Ready g d ∧ coincides d (ideal g) S := by
  obtain ⟨d,h,t⟩ := with_extra built S
  exact ⟨d,h,fun x m => (Plain.tight (built x) _).mp ⟨h.2 _,t x m⟩⟩

/-- Any assertion about the answers whose failure at the ideal gate
    is already witnessed on the pinned family plus finitely many other
    inputs, passes from all public safe gates to the ideal gate. -/
theorem locality (built : ∀ x, Thread.Built x (g x)) (P : Gate → Prop)
    (universal : ∀ d, Ready g d → P d)
    (refutable : ¬P (ideal g) → ∃ S, ∀ d, coincides d (ideal g) S → ¬P d) :
    P (ideal g) := by
  by_contra fail
  obtain ⟨S,h⟩ := refutable fail
  obtain ⟨d,s,eq⟩ := finite_extension built S
  exact h d eq (universal d s)

/-- The remaining universal gate obligation can be tested outside the
    whole equality family and any further finite list. -/
theorem residual (fp : g∈FP) (built : ∀ x, Thread.Built x (g x)) :
    (∀ d, Ready g d → ∀ S : Finset W, ∃ x, ¬Tested x ∧ x∉ S ∧
       3≤Plain.price x (g x) (d x)) ↔ P ≠ NP := by
  rw [←Plain.separate fp built]
  constructor
  · intro h d fast sound
    obtain ⟨x,_,_,v⟩ := h d ⟨fast,sound⟩ ∅
    exact ⟨x,v⟩
  intro h d safe S
  obtain ⟨r,ready,correct⟩ := with_extra built S
  let combined : Gate := fun x a => d x a && r x a
  have fast : Thread.Public combined :=
    (safe.1.and ready.1).of_iff fun _ => by simp [combined]
  have sound : ∀ x, Plain.sound x (g x) (combined x) := by
    intro x port a no
    by_cases dec : d x port = false
    · exact safe.2 _ _ a dec
    apply ready.2 _ _ a
    simpa [combined,Bool.eq_true_of_not_eq_false dec] using no
  obtain ⟨x,big⟩ := h combined fast sound
  have below (f : Gate) (imply : ∀ a, f x a=false → combined x a=false) :
      3≤Plain.price x (g x) (f x) := by
    by_contra! lt
    have one : Plain.price x (g x) (f x)=1 := by
      rw [Plain.amount (built _)] at lt ⊢; omega
    have ok := (Plain.cheapest (built x) _).mp one
    have same := (Plain.cheapest (built x) (combined x)).mpr
      (fun a m v => imply a (ok a m v))
    omega
  have first := below d (fun a e => by simp [combined,e])
  have second := below r (fun a e => by simp [combined,e])
  have away : ¬(Tested x ∨ x∈S) := fun hit => by
    have one := correct x hit
    omega
  exact ⟨x,fun a => away (.inl a),fun a => away (.inr a),first⟩

end
end FinalWeave.Endgame
#print axioms FinalWeave.Endgame.gate_or_excess
#print axioms FinalWeave.Endgame.obstruction
#print axioms FinalWeave.Endgame.locality
#print axioms FinalWeave.Endgame.residual
