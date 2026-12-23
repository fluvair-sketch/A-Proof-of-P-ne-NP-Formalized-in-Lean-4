import CubeFaceShape
import CubeNeedleOracle

/-! Same promise, same tests, same small field. The degree-one model
allows one query. Correctness for every degree-two extension has an
exponential cost. -/
namespace KnotRoundTrip.Next.Saturation.Read
open BarrierRoundTrip
open ExtensionBound MvPolynomial
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {I X : Type} [Fintype X] {T : I → (X → Bool) → Bool}
variable {K : Type} [Field K] [Fintype K]

def one (z : K) : Tree (fun _ : Unit => K) X :=
  .ask () (fun _ => z) (fun b => .leaf (decide (b=1)))

def exactOn (T : I → (X → Bool) → Bool) (R : Tree (fun _ : Unit => K) X) :=
  ∀ t P, domain T t → uniqueFit t P → R.run (fun _ => P)=all t

theorem one_query (shape : shaped T) (z : K) (n : z≠0) (o : z≠1) :
    (one (X:=X) z).depth=1 ∧ exactOn T (one z) := by
  refine ⟨?_,fun t P h fit => ?_⟩
  · simp [one,Tree.depth]
  rw [one,Tree.run,Tree.run,Bool.eq_iff_iff,decide_eq_true_iff]
  exact single shape h fit z n o

theorem needed [Nonempty I] (shape : shaped T) (R : Tree (fun _ : Unit => K) X)
    (ok : exactOn T R) : 1≤R.depth := by
  cases R with
  | ask => rw [Tree.depth];omega
  | leaf b =>
    have t : uniqueFit (fun _ : X → Bool => true) (1 : MvPolynomial X K) :=
      ⟨fun _ => by simp,fun a => by simp⟩
    have pos := ok _ _ (.inl rfl) t
    have e : b=true := pos.trans ((Wide.universal_table _).mpr fun _ => rfl)
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨S,a,g⟩ := shape i
    have p : uniqueFit (T i) (polynomial S a : MvPolynomial X K) :=
      ⟨degree _ _,fun m => by rw [g,value]⟩
    have u : all (T i)=true := (ok _ _ (.inr ⟨i,rfl⟩) p).symm.trans e
    have notAll := (Wide.universal_table _).mp u a
    rw [g,cylinder] at notAll
    exact (of_decide_eq_true notAll (fun _ _ => rfl)).elim

end
end KnotRoundTrip.Next.Saturation.Read

namespace KnotRoundTrip.Next.Saturation.Wide
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own BarrierRoundTrip
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {j pad : ℕ} {M : TM j} {C : RawCircuit}
variable {D : Index (Shore.span M pad) → RawCircuit}

theorem canonical (g : Family M pad C D) {K : Type} [Field K] [Fintype K]
    (z : K) (n : z≠0) (o : z≠1) (d : ℕ) :
    (∃ R : ExtensionBound.Tree (fun _ : Unit => K) (Fin (Shore.width (Shore.page M pad))),
      R.depth≤d ∧ Read.exactOn (surface M pad D) R) ↔ 1≤d := by
  constructor
  · rintro ⟨R,low,ok⟩
    exact (Read.needed (shape g) R ok).trans low
  intro l
  obtain ⟨eq,run⟩ := Read.one_query (shape g) z n o
  exact ⟨_,eq.trans_le l,run⟩

theorem same_field (g : Family M pad C D) (d : ℕ) :
    let L := Fin (Shore.width (Shore.page M pad))
    let D₀ := surface M pad D
    let K := fun _ : Unit => ZMod 3
    ((∃ R : ExtensionBound.Tree K L, R.depth≤d ∧
      ∀ t P, Read.domain D₀ t → OnlineExtension.Extends t P → R.run P=Read.all t) ↔
        2^(4*(Shore.page M pad).length+6)≤d) ∧
    ((∃ R : ExtensionBound.Tree K L, R.depth≤d ∧ Read.exactOn D₀ R) ↔ 1≤d) := by
  exact ⟨algebraic (K:=fun _ : Unit => ZMod 3) g () d,
    canonical g (2 : ZMod 3) (by decide) (by decide) d⟩

end
end KnotRoundTrip.Next.Saturation.Wide
