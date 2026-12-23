import CutAlgebra

/-! Exact side information for recovering an arbitrary original mask
from its merged value, when both routes exist. Four pairs, three possible
nonempty patterns per pair. Information must be retained before merging. -/
namespace BarrierRoundTrip.Cut
open Weave.OddCube (Filling Odd conv conv_involutive conv_true)
open scoped Classical
noncomputable section

def duplicate (t : Axis → Bool) : Filling := fun i => t (i.1,i.2.1)
def first (r : Filling) : Axis → Bool := fun i => r (i.1,i.2,false)

def fixedEquiv (f : Filling) (hf : Odd f) :
    {r : Filling // merged f r = r} ≃ (Axis → Bool) where
  toFun r := first r.val
  invFun t := ⟨duplicate t,(fixed hf _).mpr rfl⟩
  left_inv := by
    rintro ⟨r,h⟩
    apply Subtype.ext
    funext ⟨a,b,c⟩
    cases c
    · rfl
    · exact (congrFun ((fixed hf _).mp h) (a,b,false)).symm
  right_inv _ := rfl

theorem count_fixed {f : Filling} (hf : Odd f) :
    Fintype.card {r : Filling // merged f r = r} = 16 := by
  rw [Fintype.card_congr (fixedEquiv f hf)]
  simp [Axis]

abbrev Note := Axis → Fin 3
def trit (x y : Bool) : Fin 3 := if x then (if y then 2 else 1) else 0
def pairOfTrit (live : Bool) (z : Fin 3) : Bool × Bool :=
  if live then (decide (z≠0),decide (z≠1)) else (false,false)

theorem local_restore (x y : Bool) :
    pairOfTrit (x || y) (trit x y) = (x,y) := by cases x <;> cases y <;> rfl
theorem local_code (z : Fin 3) :
    trit (pairOfTrit true z).1 (pairOfTrit true z).2 = z ∧
      ((pairOfTrit true z).1 || (pairOfTrit true z).2) = true :=
  (by decide : ∀ z : Fin 3, trit (pairOfTrit true z).1 (pairOfTrit true z).2 = z ∧
    ((pairOfTrit true z).1 || (pairOfTrit true z).2) = true) z

def mark (r : Filling) : Note := fun i => trit (r (i.1,i.2,false)) (r (i.1,i.2,true))
def expand (a : Axis → Bool) (n : Note) : Filling := fun i =>
  let p := pairOfTrit (a (i.1,i.2.1)) (n (i.1,i.2.1))
  if i.2.2 then p.2 else p.1

theorem recovered (r : Filling) : expand (first (project r)) (mark r) = r := by
  funext ⟨a,b,c⟩
  have eq := local_restore (r (a,b,false)) (r (a,b,true))
  cases c
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

def record (f r : Filling) := mark (conv f r)
def restore (f out : Filling) (n : Note) := conv f (expand (first (conv f out)) n)

theorem restored_all {f : Filling} (hf : Odd f) (r : Filling) :
    restore f (merged f r) (record f r) = r := by
  rw [restore,merged,through,conv_involutive hf,record,recovered,conv_involutive hf]

def many (f : Filling) (n : Note) := conv f (expand (fun _ => true) n)

theorem whole {f : Filling} (hf : Odd f) (n : Note) :
    merged f (many f n) = (fun _ => true) ∧ record f (many f n) = n := by
  have all : project (expand (fun _ => true) n) = (fun _ => true) := by
    funext ⟨a,b,c⟩
    have eq := (local_code (n (a,b))).2
    cases c
    · exact eq
    · exact (Bool.or_comm _ _).trans eq
  constructor
  · rw [merged,through,many,conv_involutive hf,all,conv_true hf]
  · rw [record,many,conv_involutive hf]
    funext i
    exact (local_code (n i)).1

theorem count : Fintype.card Note = 81 := by simp [Note,Axis]

def storage (T : Filling → Filling) (Y : Type) :=
  ∃ (save : Filling → Y) (load : Filling → Y → Filling), ∀ r, load (T r) (save r) = r

theorem minimum {f : Filling} (hf : Odd f) (Y : Type) [Fintype Y] :
    storage (merged f) Y ↔ 81 ≤ Fintype.card Y := by
  constructor
  · rintro ⟨save,load,ok⟩
    have inj : Function.Injective (fun n => save (many f n)) := by
      intro a b eq
      change save (many f a) = save (many f b) at eq
      have x := ok (many f a)
      have y := ok (many f b)
      rw [(whole hf a).1,eq] at x
      rw [(whole hf b).1] at y
      exact (whole hf a).2.symm.trans
        ((congrArg (record f) (x.symm.trans y)).trans (whole hf b).2)
    rw [← count]
    exact Fintype.card_le_of_injective _ inj
  · intro le
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Note ≤ Fintype.card Y by rwa [count])
    refine ⟨fun r => e (record f r),fun out y => restore f out (Function.invFun e y),fun r => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun e.injective]
    exact restored_all hf r

theorem bits {f : Filling} (hf : Odd f) :
    storage (merged f) (Fin 7 → Bool) ∧ ¬storage (merged f) (Fin 6 → Bool) := by
  rw [minimum hf,minimum hf]
  simp

end
end BarrierRoundTrip.Cut
#print axioms BarrierRoundTrip.Cut.count_fixed
#print axioms BarrierRoundTrip.Cut.restored_all
#print axioms BarrierRoundTrip.Cut.minimum
#print axioms BarrierRoundTrip.Cut.bits
