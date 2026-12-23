import OwnPortExact

/-! Bind the clocks, density and arithmetic back to one source.
The machine, common row search and scale multiplier are chosen
before n. The physical deadline t and dyadic precision q remain
independent. At every admissible precision this model attains
the nondiscounted bound, including at intermediate deadlines. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.TM
open KnotRoundTrip.Next
open PNP.Replay PNP.ArithmeticTransfer
open PNP.Weaving (Supply)
open Needle (Bits Probe)
open scoped Classical
noncomputable section

variable {n j k J : ℕ} {σ : Type} (b : Board (3*n)) (P : Probe σ Bits) (s : Supply)

def AtScale (U : ℕ → ℕ) :=
  b.failure=PNP.KernelTensor.matrix s.middle n ∧
  b.Answers P ∧
  2*b.page.length+2+2^(3*n)≤U (2*b.page.length+2+b.base.length) ∧
  ∀ t, (b.visited P t).card≤t ∧
    (∀ a i h j, b.step P t a i j≠0 → ∀ d, b.step P t a h d≠0 → i=h) ∧
    2^(3*n)≤(b.misses P t).card+labels (b.answer P t) ∧
    labels (b.answer P t)≤(b.visited P t).card+1 ∧
    (∃ u : Joint s n, u.run=b.replay P t ∧ (∀ q, u.precise q) ∧
      (∀ q, u.first.price q=q*(b.misses P t).card) ∧
      (∀ q, u.second.price q=q*(b.paid P t).card) ∧
      ∀ q, u.charge q=q*2^(3*n)) ∧
    ∀ q, 4*(3*n)≤q → IsLeast {v : ℕ | ∃ u : Joint s n,
      u.run=b.replay P t ∧ u.precise q ∧ u.charge q=v} (q*2^(3*n))

theorem real {U : ℕ → ℕ} {F : Bits → Bits} (M : TM k)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (time : M.ComputesInTime F U) (pos : 0<n) :
    AtScale b (Needle.skip M b.page) s U := by
  let R := Needle.skip M b.page
  have ok := b.honest M audit time
  refine ⟨b.kernel s,ok,b.time_lower s M audit time pos,fun t => ?_⟩
  exact ⟨b.visited_card R t,fun a _ _ _ x _ y => b.one_step R t a x y,
    b.trade R t s pos,b.image R t,b.exact R t s ok,fun _ h => b.saturated R t s ok pos h⟩

set_option maxHeartbeats 750000 in
theorem global {A : TM j} {F : Bits → Bits} (g : Global A F J) :
    ∃ (k : ℕ) (M : TM k) (U : ℕ → ℕ) (d : ℕ),
      M.ComputesInTime F U ∧ BigO U (·^d) ∧
      ∀ n : ℕ, 0<n →
        ∃ (x : Qualified A) (b : Board (3*n)),
          b.page∈Cylinder.block A (J*2^n) ∧ b.page.length=J*2^n ∧ b.page∉Shore.Q ∧
          Origin A x b ∧ AtScale b (Needle.skip M b.page) s U := by
  obtain ⟨d,k,M,U,run,time⟩ := g.search
  refine ⟨k,M,U,d,run,time,fun n p => ?_⟩
  obtain ⟨x,b,whereAt,len,reject,yes⟩ := board A n g.pages
  exact ⟨x,b,whereAt,len,reject,yes,real b s M g.honest run p⟩

theorem main :
    ∃ (j : ℕ) (A : TM j) (F : Bits → Bits) (J : ℕ)
      (k : ℕ) (M : TM k) (U : ℕ → ℕ) (d : ℕ),
      Global A F J ∧ M.ComputesInTime F U ∧ BigO U (·^d) ∧
      ∀ n : ℕ, 0<n →
        ∃ (x : Qualified A) (b : Board (3*n)),
          b.page∈Cylinder.block A (J*2^n) ∧ b.page.length=J*2^n ∧ b.page∉Shore.Q ∧
          Origin A x b ∧ AtScale b (Needle.skip M b.page) s U := by
  obtain ⟨j,A,F,J,g⟩ := source s
  obtain ⟨k,M,U,d,t⟩ := global s g
  exact ⟨j,A,F,J,k,M,U,d,g,t⟩

end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.real
#print axioms CoastlineQ.Own.Port.main
