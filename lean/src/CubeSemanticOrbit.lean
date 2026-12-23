import CubeLate

/-! A genuine two-cycle, before choosing any core. One of the two
exceptions can have exponentially many spellings. The two outputs of
the actual fixed refuter determine literal names of the orbit. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own Feedback.Native FinalWeave.Cube Drop
open scoped Classical
noncomputable section
variable {p u x y z r c d : W} {A F R H : W → W} {q : Polynomial ℕ}

def left (F : W → W) (p : W) := F (pair p (Head.automatic p))
def right (F H : W → W) (p : W) := F (pair p (H p))
def answer (F H : W → W) (w : W) :=
  choose F (port (pairFst w) (Head.automatic (pairFst w)) (H (pairFst w)) (pairSnd w))
def tick (A R : W → W) (p u : W) := defend R p (A (pair p u))

private theorem decision {P : Prop} {x y : W} {a b : Decidable P} :
    @ite W P a x y = @ite W P b x y := by rw [Subsingleton.elim a b]

theorem answer_at (F H : W → W) (p u : W) :
    answer F H (pair p u) =
      if demand p (left F p) u then left F p else right F H p := by
  simp only [answer,choose,port,pairFst_pair,pairSnd_pair,left,right]
  exact decision

theorem cost (f : F∈FP) (h : H∈FP) :
    left F∈FP ∧ right F H∈FP ∧ answer F H∈FP := by
  have fst := mem_FP_pair id_mem_FP Head.automatic_fp
  have args := mem_FP_pair (mem_FP_comp pairFst_mem_FP fst)
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP h) pairSnd_mem_FP)
  exact ⟨mem_FP_comp fst f,mem_FP_comp (mem_FP_pair id_mem_FP h) f,
    mem_FP_comp args (algorithm f)⟩

theorem tick_fp (a : A∈FP) (k : R∈FP) :
    (fun w => tick A R (pairFst w) (pairSnd w))∈FP :=
  mem_FP_comp (mem_FP_pair pairFst_mem_FP
    (mem_FP_comp (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP) a)) k

theorem singleton (v : p∈Shore.dom) (no : p∉Shore.Q)
    (e : Cube.Fault p d z) (a : allows p z c) : Cube.Fault p c z := by
  have miss : ¬demand p c z := fun yes => no (all_rows v a yes).2
  refine ⟨a.1,e.2.1,fun w width => ⟨fun bad => ?_,fun eq => eq.symm ▸ miss⟩⟩
  exact (e.2.2 _ width).mp (mt (a.2 w width bad d e.1).mpr ((e.2.2 _ e.2.1).mpr rfl))

structure Orbit (p : W) (F H R : W → W) : Prop where
  low : allows p (Head.automatic p) (left F p)
  high : Cube.Fault p (right F H p) (H p)
  apart : ¬ same p (Head.automatic p) (H p)
  law : answers p (Head.automatic p) (H p) (fun r => answer F H (pair p r))
  jump : let x := defend R p (left F p)
         let z := H p
         x.length=Shore.width p ∧ x≠z ∧ same p (Head.automatic p) x ∧
         tick (answer F H) R p x=z ∧ tick (answer F H) R p z=x ∧
         (∀ r, tick (answer F H) R p r=x ∨ tick (answer F H) R p r=z)

theorem orbit (v : p∈Shore.dom) (no : p∉Shore.Q)
    (f : gives F) (r : Crossing.contest R)
    (head : mandatory p (Head.automatic p))
    (other : Cube.Fault p d (H p)) (diff : ¬same p (Head.automatic p) (H p)) :
    Orbit p F H R := by
  have price : allows p (Head.automatic p) (left F p) := f _ _ ((exact ..).mp head)
  have side := solo other
  have high : Cube.Fault p (right F H p) (H p) :=
    singleton v no other (f _ _ ((exact ..).mp side))
  have got : defend R p (right F H p)=H p := Cube.forced_answer v r high
  have take : answers p (Head.automatic p) (H p) (fun t => answer F H (pair p t)) := by
    intro t w
    simp only [answer,pairFst_pair,pairSnd_pair]
    exact works f head side diff t w
  let x := defend R p (left F p)
  have first : x.length=Shore.width p ∧ ¬demand p (left F p) x :=
    (r _ v _).mp (fun yes => no ((Shore.original _).mpr ⟨v,_,price.1,yes⟩))
  have sameX := price.2 _ first.1 first.2
  have pass : demand p (left F p) (H p) :=
    Classical.byContradiction fun g => diff (price.2 _ other.2.1 g)
  refine ⟨price,high,diff,take,first.1,fun eq => diff (eq ▸ sameX),sameX,?_,?_,fun t => ?_⟩
  · rw [tick,answer_at,ite_eq_right first.2];exact got
  · rw [tick,answer_at,ite_eq_left pass]
  rw [tick,answer_at]
  split
  · exact .inl rfl
  exact .inr got

end
end KnotRoundTrip.Next.Saturation.Semantic
