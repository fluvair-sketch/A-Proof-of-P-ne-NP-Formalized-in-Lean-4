import ArityRecovery

/-! Characterize the information in the second P board without using variable names of the internal layout. It is exactly the full public packet relation. The original formula order cannot be recovered from this word. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open Shores (span payload side)
open Thread (candidate verifies best)
open BarrierRoundTrip.Positive (validPacket witness)
def visible (x y : W) := ∀ a w, validPacket x a w ↔ validPacket y a w
def all_candidates (x y : W) := ∀ a, candidate x a ↔ candidate y a

theorem diagonal (x a : W) : validPacket x a (BarrierRoundTrip.Positive.pack a a) ↔ candidate x a := by
  rw [BarrierRoundTrip.Positive.packed,witness]
  exact ⟨fun k => k.2.1,fun v => ⟨v.1,v,le_rfl⟩⟩
theorem from_public (h : visible x y) : all_candidates x y := by
  intro a;rw [←diagonal,←diagonal,h]
theorem dimensions (h : all_candidates x y) : x.length=y.length := by
  have t := ((h _).mp (Thread.fallback x)).1
  rw [Shores.repeated,List.length_replicate,span,span] at t
  omega
theorem realize (p : ThreeSAT.Witness x w) :
    ∃ a, candidate x a ∧ side a=true ∧ payload a=w := by
  have le := ThreeSAT.witness_length_le _ _ p
  let pad := List.replicate (span x-(2*w.length+3)) false
  let a := true :: pair w pad
  have g : payload a=w := by simp [payload,a]
  refine ⟨a,⟨?_,.inr ⟨rfl,?_⟩⟩,rfl,g⟩
  · simp only [a,List.length_cons,pair_length,pad,List.length_replicate,span];omega
  rw [verifies,g]; exact p
theorem recover_ticket (h : all_candidates x y) (p : ThreeSAT.Witness x w) :
    ThreeSAT.Witness y w := by
  obtain ⟨a,g,f,b⟩ := realize p
  rcases ((h a).mp g).2 with r|⟨_,t⟩
  · rw [r,Shores.repeated_side] at f;contradiction
  rw [verifies,b] at t; exact t
theorem adequate (h : all_candidates x y) : word x=word y := by
  have l := dimensions h
  rw [eq_iff]
  refine ⟨l,fun a => Bool.eq_iff_iff.mpr ?_⟩
  have f : save x a=save y a := by rw [save,save,l]
  rw [←passes,←passes,f]
  exact ⟨recover_ticket h,recover_ticket (fun a => (h a).symm)⟩
theorem common (p : word x=word y) : all_candidates x y := by
  have w : ∀ a, verifies x a ↔ verifies y a := by
    intro a;rw [verifies,verifies,←tests,←tests,p]
  have s : span x=span y := by rw [span,span,((eq_iff x y).mp p).1]
  intro a;simp only [candidate,Shores.repeated,s,w]
theorem exact_public (x y : W) : word x=word y ↔ visible x y := by
  refine ⟨fun p a w => ?_,fun h => adequate (from_public h)⟩
  have s : span x=span y := by rw [span,span,((eq_iff x y).mp p).1]
  simp only [validPacket,witness,s,common p _]

theorem minimal {K : Type} (C : W → K) (test : K → W → W → Prop)
    (reads : ∀ x a w, test (C x) a w ↔ validPacket x a w) :
    ∀ x y, C x=C y → word x=word y := by
  intro x y h
  rw [exact_public];intro a b
  rw [←reads,←reads,h]

def short : CNF := []
def longer : CNF := [[.negVar 0,.pos 0,.negVar 0]]
theorem mismatch :
    compress short.encode=compress longer.encode ∧ word short.encode≠word longer.encode := by
  have g : short.Is3CNF := by intro c h;cases h
  have v : longer.Is3CNF := by
    intro c h;rw [List.mem_singleton.mp h];rfl
  constructor
  · rw [coding,decoded_input g,decoded_input v]
    intro a;cases h : a 0 <;>
      simp [short,longer,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,h]
  intro p
  exact (by decide : short.encode.length≠longer.encode.length) ((eq_iff _ _).mp p).1
theorem no_old_peak :
    ¬∃ H : W → W, ∀ x, best x (H (compress x)) := by
  rintro ⟨H,g⟩
  have k := (g short.encode).1.1
  rw [mismatch.1,(g longer.encode).1.1,span,span] at k
  exact (by decide : longer.encode.length≠short.encode.length) (by omega)

end
end KnotRoundTrip.Next.Scope.Arity
