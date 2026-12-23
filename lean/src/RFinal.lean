import RBills
import RSeal

/-! A shared location for the topological, local, and actual receipt
tests. This is a reduction of the original obligation. The forward
implication uses separation explicitly; it cannot be used to prove it. -/
namespace KnotRoundTrip.Next.Register
open Complexity Complexity.SAT BarrierRoundTrip PNP
open PNP.TriangleSimulation (Probe)
open Thread (Public Built)
open Plain (sound price)
open Edge (W Y Good)
open Universal.Hide (Protected)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {r : Reduction} {c : Probe}

def Certificate (r : Reduction) (g : W → W) (d : Gate) (c : Probe)
    (x a : W) (b : Bool) (n : ℕ) :=
  let z := r.apply (pair x a)
  Edge.same_clock c x a b ∧ Edge.change c x a b ∧
    Protected n c (Edge.word x a) (Edge.word x (a++[b])) ∧
    Paid z (g z) (d z) ∧ Rates c x a ∧
    (∃ t : Replay.Book 6, t.run=run c x a ∧ Replay.Accurate t 24 ∧ t.total 24=1536)

theorem combine (built : ∀ z, Built z (g z)) (ok : ∀ z, sound z (g z) (d z))
    (v : Good c) (p : agrees r d c) {x a : W} {b : Bool}
    (short : a.length≤x.length) (j : Edge.change c x a b) (n : ℕ) :
    Certificate r g d c x a b n := by
  have eq := Edge.even c short b
  exact ⟨eq,j,(Universal.Hide.same _ _ _ _ (eq.1.trans eq.2.1.symm)).mpr j,
    same_source built ok v p j,measured v j,unaltered _ _ _⟩

def Demand (r : Reduction) (g : W → W) (N : ℕ → ℕ) (k B : ℕ) :=
  ∀ d : Gate, Public d → (∀ z, sound z (g z) (d z)) →
    ∀ c : Probe, 0<c.degree → agrees r d c →
      ∃ x w a b t, ThreeSAT.Witness x w ∧ B≤x.length ∧ w.length^k≤x.length ∧
        w=a++b::t ∧ Certificate r g d c x a b (N x.length)

theorem final (r : Reduction) (fp : g∈FP) (built : ∀ z, Built z (g z))
    (N : ℕ → ℕ) (k B : ℕ) :
    (ArithmeticTransfer.SourceTransfer ↔ Demand r g N k B) ∧
    (P≠NP ↔ Demand r g N k B) ∧
    (P=NP ↔ ∃ d, Public d ∧ ∀ x, exactSecond x (g x) (d x)) := by
  have e : P≠NP ↔ Demand r g N k B := by
    constructor
    · intro sep d _ ok c pos p
      have v := good built ok pos p
      obtain ⟨x,w,a,b,t,j,y,s,u,q⟩ := (Edge.target k B).2.1.mp sep c v
      obtain ⟨l,o⟩ := (Edge.physical _ _ _ _).mp q
      exact ⟨x,w,a,b,t,j,y,s,u,combine built ok v p l o _⟩
    intro h eq
    obtain ⟨d,fast,t⟩ := (Plain.precise_iff fp built).mpr eq
    obtain ⟨c,good',p⟩ := compiler r built fast (fun x => (t x).1)
    obtain ⟨x,w,a,b,rest,_,_,_,_,q⟩ := h d fast (fun x => (t x).1) c good'.clock p
    let z := r.apply (pair x a)
    have paid : Paid z (g z) (d z) := q.2.2.2.1
    exact not_lt_of_ge paid.2.2.2.2.1 (t z).2
  exact ⟨Positive.Lap.r1_strength.trans e,e,(criterion fp built).symm⟩

/-- Check that the shared certificate is not vacuous. One unconditional
uniform gate, arbitrarily large legal instances, any hiding depth. -/
def control (m : ℕ) := (Control.exampleCNF (m+1)).encode
def deny : Gate := fun _ _ => true
theorem quick : Public deny := (FPPred.const True).of_iff fun _ => by simp [deny]
theorem safe_deny (z y : W) : sound z y (deny z) := by intro _ _ h;contradiction

theorem sample (m : ℕ) : ThreeSAT.Witness (control m) [true] ∧
    ¬ThreeSAT.Witness (control m) [] ∧ (control m).length=14*(m+1) := by
  have t := Control.examples (m+1)
  refine ⟨⟨⟨_,rfl,by simp,?_⟩,((Control.bright_iff _).mp t.1).2⟩,?_,t.2⟩
  · apply List.all_eq_true.mpr
    intro u v
    have a : u=Control.clause := (List.mem_replicate.mp v).2
    subst u;rfl
  rintro ⟨⟨φ,e,_,h⟩,_⟩
  have eq : Control.exampleCNF (m+1)=φ := CNF.encode_injective e
  subst φ
  rw [Control.exampleCNF,List.replicate_succ,CNF.eval_cons] at h
  exact Bool.false_ne_true (Bool.and_eq_true_iff.mp h).1

theorem control_case (r : Reduction) (built : ∀ z, Built z (g z)) :
    ∃ c, Good c ∧ agrees r deny c ∧
      ∀ m n, Certificate r g deny c (control m) [] true n := by
  obtain ⟨c,v,a⟩ := compiler r built quick (fun z => safe_deny z _)
  refine ⟨c,v,a,fun m n => combine built (fun z => safe_deny z _) v a (by simp) ?_ n⟩
  rw [Edge.changed]
  refine ⟨?_,v.lower _ _ (sample m).1⟩
  exact fun h => ((a _ _).mp h).elim (sample m).2.1 (fun t => Bool.false_ne_true t.symm)

end
end KnotRoundTrip.Next.Register
