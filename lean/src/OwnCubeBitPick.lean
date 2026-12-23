import OwnCubeBitPickRead

/-! A feedback ring for this chooser uses just the selected
dependency. At that coordinate the returned native row negates
the challenge bit. The two row words may differ elsewhere too. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port (Dialogue)
open scoped Classical
noncomputable section

variable {p x y : W} {F R d : W → W} {w : ℕ}

/-- The policy looks at the least differing coordinate. -/
theorem earlier_equal {i : ℕ} (l : i<pivot x y) : letter x i=letter y i := by
  unfold pivot at l
  have before := List.not_of_lt_findIdx l
  rw [List.getElem_range] at before
  exact of_not_not (of_decide_eq_false before)

theorem only_coordinate (l : pivot x y<w)
    (u : Feedback.Native.Ring w (bitPick F p x y) d) (i : Fin u.n) :
    (u.steps i).1.val=pivot x y := by
  let j : Fin w := ⟨pivot x y,l⟩
  by_contra ne
  have away : j≠(u.steps i).1 := fun eq => ne (congrArg Fin.val eq.symm)
  have same : letter (word (u.first i)) (pivot x y)=letter (word (u.second i)) (pivot x y) :=
    (congrFun (round (u.first i)) j).trans
      (((u.change i).1.2 j away).trans (congrFun (round (u.second i)) j).symm)
  apply u.distinct i
  rw [bitPick,bitPick,same]

theorem one_step (l : pivot x y<w)
    (u : Feedback.Native.Ring w (bitPick F p x y) d) : u.n=1 := by
  have pos := u.pos
  by_contra ne
  let i : Fin u.n := ⟨0,pos⟩
  let j : Fin u.n := ⟨1,by omega⟩
  have eq : (u.steps i).1=(u.steps j).1 :=
    Fin.ext ((only_coordinate l u i).trans (only_coordinate l u j).symm)
  exact (Nat.zero_ne_one (congrArg Fin.val (show i=j from u.simple eq)))

variable (f : ForEach F) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (audit : Crossing.contest R) (left : x∈forcedSet p) (right : y∈forcedSet p)
    (ne : x≠y)
include f valid no audit left right ne

theorem negative_bit (v : Feedback.Native.Row p) :
    let i : Fin (Shore.width p) := ⟨pivot x y,(coordinate left right ne).1⟩
    operation (Shore.width p) (bitPick F p x y) (defend R p) v i= !(v i) := by
  let i : Fin (Shore.width p) := ⟨pivot x y,(coordinate left right ne).1⟩
  have l := forced_answer valid audit (f _ _ ((mandatory_iff valid no).mp (member.mp left)))
  have r := forced_answer valid audit (f _ _ ((mandatory_iff valid no).mp (member.mp right)))
  have bit : letter (word v) (pivot x y)=v i := congrFun (round v) i
  have opposite : ∀ a b c : Bool, a≠b → (if c=a then b else a)=(!c) := by decide
  have target := opposite (letter x (pivot x y)) (letter y (pivot x y)) (v i)
    (coordinate left right ne).2
  change operation (Shore.width p) (bitPick F p x y) (defend R p) v i= !(v i)
  rw [operation,bitPick,bit]
  by_cases h : v i=letter x (pivot x y)
  · rw [ite_eq_left h,r]
    rw [ite_eq_left h] at target
    exact target
  rw [ite_eq_right h,l]
  rw [ite_eq_right h] at target
  exact target

/-- The same ring works for every core. The selected orientation
uses its unique dependency, and the two failure rows are exactly
the pair given before the core was fixed. -/
theorem single_ring :
    ∃ u : Feedback.Native.Ring (Shore.width p) (bitPick F p x y) (defend R p),
      u.n=1 ∧ ∀ i : Fin u.n, (u.steps i).1.val=pivot x y ∧
        ∀ T, Core p T → u.failures={x,y} ∧
          ∃ g, Locked p x y (bitPick F p x y) (defend R p) u g i := by
  have empty : Orient.Strong p [] (bitPick F p x y) (defend R p) :=
    bit_strong f valid no audit left right ne (by simp) (by simp)
  obtain ⟨u⟩ := Feedback.Native.ring (PairFace.legal valid no audit empty)
  have pos := (coordinate left right ne).1
  refine ⟨u,one_step pos u,fun i => ⟨only_coordinate pos u i,fun T core => ?_⟩⟩
  have face := pairFace core left right ne
  have good := all_cores_bit f valid no audit left right ne T core
  exact ⟨face.support good u,PairFace.lock u i face good⟩

omit f valid no audit left right ne in
/-- The same full-input FP program and the same one-read dialogue
are chosen without a list of the core's other rows. -/
theorem policy {F : W → W} (fp : F∈FP) (works : ForEach F) :
    ∃ B∈FP, (∀ p x y v, B (request p x y v)=bitPick F p x y v) ∧
    ∀ p x y, p∈Shore.dom → p∉Shore.Q → x∈forcedSet p → y∈forcedSet p → x≠y →
      (∀ r, (∃ d : Dialogue Bool r 0, Realizes F p x y d) ↔ 0<r) ∧
      ∀ R, Crossing.contest R → ∀ T, Core p T →
        Orient.Strong p (rest T x y) (fun v => B (request p x y v)) (defend R p) ∧
        Orient.Strong p (rest T x y) (reader F p x y 0).call (defend R p) := by
  obtain ⟨B,h,eq⟩ := uniform_bit fp
  refine ⟨B,h,eq,fun p x y dom out xl yr apart =>
    ⟨min_reads works dom out xl yr apart,fun R audit T core => ?_⟩⟩
  have same : (fun v => B (request p x y v))=bitPick F p x y := funext (eq p x y)
  rw [same]
  have good := all_cores_bit works dom out audit xl yr apart T core
  exact ⟨good,good⟩

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.earlier_equal
#print axioms CoastlineQ.Own.Cube.Implicit.negative_bit
#print axioms CoastlineQ.Own.Cube.Implicit.single_ring
#print axioms CoastlineQ.Own.Cube.Implicit.policy
