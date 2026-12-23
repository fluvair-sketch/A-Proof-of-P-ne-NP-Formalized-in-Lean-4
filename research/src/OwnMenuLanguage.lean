import OwnMenuQuery
import OwnMenuWord
import OwnAuthority

/-! The firmware may be chosen after selecting the two tests,
but before the clock and controller labels. The added test does
not consume an extra alternation. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (Bits)
open scoped Classical
noncomputable section

def question (L : ℕ → ℕ) : Language :=
  Contest.question L ∪ {p | job U F (L p.length) p}

def expanded : Language := Contest.expanded ∪ {z | job U F z.length (pairFst z)}

theorem easy (eq : Complexity.P=Complexity.NP) : expanded∈Complexity.P :=
  P_union (Contest.padded eq)
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse eq (padded U F U_fp F_fp))

theorem cast (c : ℕ) :
    {p | Expand.page c p∈expanded}=question (Contest.allowance c) := by
  ext p
  change (Contest.job (Expand.page c p).length (pairFst (Expand.page c p)) ∨
    job U F (Expand.page c p).length (pairFst (Expand.page c p))) ↔
    (Contest.job (Contest.allowance c p.length) p ∨ job U F (Contest.allowance c p.length) p)
  rw [Expand.left,Expand.size,Contest.allowance]

theorem normalized {L : Language} (p : L∈Complexity.P) :
    ∃ K B : ℕ, 0<K ∧ ∀ c : ℕ, 0<c →
      ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ),
        (∀ n, T n≤B*(n+2)^K*2^(K*(n/c))) ∧
        Pace.Exact {x | Expand.page c x∈L} (Reset.normalize M) T := by
  obtain ⟨j,A,S,a,poly,_,ok⟩ := Pace.marked p
  have price : PolyBound S := Complexity.BigO.pow_polynomial_bound poly
  obtain ⟨D,e,h⟩ := price.exists_mul_pow_bound
  exact ⟨e+1,D*3^e+12,Nat.succ_pos _,fun c hc =>
    ⟨_,seqTM (Expand.prepare c j) (Expand.feed A),Expand.time c S,
      Expand.estimate h c,Expand.exact_time c hc ok⟩⟩

theorem choose (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (c : ℕ), 0<c ∧
      Pace.Exact (question (Contest.allowance c)) (Publish.machine (Reset.normalize M)) T ∧
      Growth.modest T := by
  obtain ⟨K,B,pos,alg⟩ := normalized (easy eq)
  let c := 256*K
  have p : 0<c := by unfold c; omega
  obtain ⟨j,M,t,limit,run⟩ := alg c p
  rw [cast] at run
  let T := fun n => t n+4
  have bound (n : ℕ) : T n≤(B+4)*(n+2)^K*2^(K*(n/c)) := by
    have old := limit n
    have wide : 1≤(n+2)^K*2^(K*(n/c)) := by
      change 0<_; positivity
    unfold T
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4]
    omega
  exact ⟨j,M,T,c,p,Publish.publish run,Growth.expand pos (le_refl (256*K)) bound⟩

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.easy
#print axioms CoastlineQ.Own.Menu.choose
