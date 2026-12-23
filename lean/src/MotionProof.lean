import MotionFirst

/-! A general forced crossing on two actual runs, with the exact
joint ambiguity on each side of the crossing. This proof uses
neither a time upper bound nor access to the pre-translation word. -/
namespace KnotRoundTrip.Next.Motion
open Complexity
open BarrierRoundTrip.Stars (W)
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)
variable {x y : W} {t i j n m : ℕ}

def resulting (L : Language) (x : W) (t : ℕ) :=
  final M x t ∧ bit M x t=Γ.ofBool (decide (x∈L))
def contains (L : Language) := ∀ x, ∃ t, resulting M L x t
def cutAt (x : W) (i t : ℕ) := first M x i t ∧ actual M x (t+1)

theorem realizes {L : Language} {T : ℕ → ℕ} (q : M.DecidesInTime L T) : contains M L := by
  intro x
  obtain ⟨c,t,_,r,h,v,w⟩ := q x
  have e : state M x t=c := M.runCfg_of_reachesIn r
  refine ⟨t,⟨reached M _ _ r,by rw [e];exact h⟩,?_⟩
  rw [bit,e]
  by_cases p : x∈L
  · rw [v p,decide_eq_true p];rfl
  rw [w p,decide_eq_false p];rfl

theorem next_actual (f : final M x m) (a : ¬M.halted (state M x t)) : actual M x (t+1) := by
  have e : t<m := by
    by_contra! p
    exact a (by rw [advance M f.2 p];exact f.2)
  exact during M f.1 e

structure Common (x y : W) (i t : ℕ) : Prop where
  left : cutAt M x i t
  right : cutAt M y i t
  together : history M x y t
  split : read M x t≠read M y t

theorem collision (c : Cache.Cut x y i) (f : final M x m) (g : final M y n)
    (r : bit M x m≠bit M y n) : ∃ t, Common M x y i t := by
  have p : bit M x (m+n)≠bit M y (m+n) := by
    rw [bit,bit,advance M f.2 (by omega),advance M g.2 (by omega)]
    exact r
  obtain ⟨t,q,h⟩ := compulsory M c p
  obtain ⟨a,b,d⟩ := same_visit M c h
  obtain ⟨u,v⟩ := needed M a p q.le
  exact ⟨t,⟨h,next_actual M f u⟩,⟨b,next_actual M g v⟩,a,d⟩

theorem compulsory_read {L : Language} (a : contains M L)
    (c : Cache.Cut x y i) (l : x∉L) (r : y∈L) : ∃ t, Common M x y i t := by
  obtain ⟨_,u,p⟩ := a x
  obtain ⟨_,v,q⟩ := a y
  exact collision M c u v (by rw [p,q,decide_eq_false l,decide_eq_true r];decide)

theorem exact_intersection {u : ℕ} (R : TM u) (S : Set W) (l : i<x.length) (v : cutAt M x i t) :
    compatible M S x t=Cache.candidates R S x i ∧
    compatible M S x (t+1)=Cache.candidates R S x (i+1) := by
  obtain ⟨e,f⟩ := new_bit M v.1 l
  rw [intersection,intersection,e,f,Cache.intersection R _ l.le,Cache.intersection R _ l]
  exact ⟨rfl,rfl⟩

theorem genuine {S : Set W} (v : cutAt M x i t) (r : y∈compatible M S x (t+1)) :
    actual M y (t+1) := by
  have a := r.2.2
  have q (j) (l : j≤t+1) : actual M y j := by
    induction j with
    | zero => exact .zero
    | succ j ih =>
      have s := (a j (by omega)).1
      have b : ¬M.halted (state M x j) := by
        intro h
        have p := M.reachesIn_le_halt v.2 (during M v.2 (show j≤t+1 by omega)) h
        omega
      have d : (state M y j).state≠M.qhalt := fun h => b (s.1.trans h)
      apply TM.reachesIn_snoc (ih (by omega))
      change M.step (state M y j)=some ((M.step (state M y j)).getD _)
      rw [TM.step,ite_eq_right d];rfl
  exact q _ le_rfl
end
end KnotRoundTrip.Next.Motion
