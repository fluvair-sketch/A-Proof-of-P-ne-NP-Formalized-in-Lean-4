import ArityCost
import ArityQuotient
import ArityRequest

/-! One answer from the current board precedes all threshold questions. Later questions use only that single answer and their own public threshold. They never call the original verifier on x. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open BarrierRoundTrip.Positive (pack_fp all_by_max accepts yes exhaustive validPacket)
open BarrierRoundTrip.Positive.Lap (Correct RunsOn)
open Thread (leading)
def applicable (a h : W) := leading a h ∨ a=h
def reply (h a : W) :=
  if applicable a h then BarrierRoundTrip.Positive.pack a h else []
def run (H : W → W) (r : W) := reply (H (word (pairFst r))) (pairSnd r)

theorem rule (a h : W) : applicable a h ↔ a.length=h.length ∧ a≤h := by
  constructor
  · rintro (r|rfl)
    · exact ⟨r.1,((Thread.leading_iff _ _ r.1).mp r).le⟩
    exact ⟨rfl,le_rfl⟩
  rintro ⟨u,v⟩
  rcases v.eq_or_lt with g|g
  · exact .inr g
  exact .inl ((Thread.leading_iff _ _ u).mpr g)
theorem allowed (f : Thread.best x h) (a : W) : applicable a h ↔ yes x a := by
  rw [rule,BarrierRoundTrip.Positive.accepts f,f.1.1]
theorem truth (f : Thread.best x h) :
    (yes x a → exhaustive x a (reply h a)) ∧ (¬yes x a → reply h a=[]) := by
  constructor
  · intro g
    rw [reply,ite_eq_left ((allowed f _).mpr g)]
    exact all_by_max f g
  intro g
  exact ite_eq_right (fun d => g ((allowed f _).mp d))
variable {H : W → W}
theorem start (H : W → W) (x a : W) : run H (pair x a)=reply (H (word x)) a := by
  rw [run,pairFst_pair,pairSnd_pair]
theorem right (ok : complete H) : Correct (fun _ => True) (run H) := by
  constructor
  · intro x a
    rw [start]
    by_cases g : yes x a
    · exact fun _ => ((truth (ok x)).1 g).1
    exact fun h => (h ((truth (ok x)).2 g)).elim
  intro x _ a g
  rw [start]
  exact (truth (ok x)).1 g

theorem reply_fp {A B : W → W} (u : A∈FP) (v : B∈FP) :
    (fun z => reply (A z) (B z))∈FP := by
  have y : FPPred (fun z => applicable (B z) (A z)) :=
    (Thread.leading_fp v u).or (Board.eq_fp v u)
  exact y.ite_mem_FP (pack_fp v u) (constFn_mem_FP [])
theorem clock (eq : P=NP) (p : H∈FP) (h : complete H) :
    RunsOn (fun _ => True) (run H) := by
  have F := mem_FP_comp pairFst_mem_FP (cost.mpr eq)
  have D := mem_FP_comp F p
  have u := reply_fp D pairSnd_mem_FP
  exact BarrierRoundTrip.Positive.Lap.timed u (right h)
theorem efficient :
    (∃ H∈FP, complete H ∧ RunsOn (fun _ => True) (run H)) ↔ P=NP := by
  constructor
  · rintro ⟨_,_,_,q⟩
    exact BarrierRoundTrip.Positive.Lap.uniform.mp ⟨_,q⟩
  intro k
  obtain ⟨H,g,t⟩ := selected k
  exact ⟨H,g,t,clock k g t⟩

def maxOrNone (S : Finset W) := if h : S.Nonempty then S.max' h else []
def unrestricted (z : W) : W := maxOrNone (keySet (frame z) (named z))
theorem select_max (S : Finset W) (mem : ∀ a, a∈S ↔ Thread.candidate x a) :
    Thread.best x (maxOrNone S) := by
  have ne : S.Nonempty := ⟨_,(mem _).mpr (Thread.fallback x)⟩
  rw [maxOrNone,dite_eq_left ne]
  exact ⟨(mem _).mp (S.max'_mem ne),fun b h => Finset.le_max' S b ((mem b).mpr h)⟩
theorem total : complete unrestricted := by
  intro x
  apply select_max
  intro a
  rw [mem_keySet,correct,frame_size]
  exact ⟨And.right,fun ok => ⟨ok.1.le,ok⟩⟩

end
end KnotRoundTrip.Next.Scope.Arity
