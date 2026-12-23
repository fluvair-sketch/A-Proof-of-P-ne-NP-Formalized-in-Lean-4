import Alternator

/-! # From a prefix-causal menu to many physical page reversals

This finite-stage statement does not assume R1. A compiler may calculate
its final source *after* the history is chosen. The refinement hypothesis
must be proved for the resulting public observations, including any tests
that can see that source. In particular it is NOT an assumption we make
about every P reader. The fully explicit restricted example is in braid.py.
-/
namespace CausalPage
open Book PNP LivePairs LiveFork Routes Observation QuotientWalk
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

structure Trial (C Y : Type) (n : ℕ) (obs : Page → Y) where
  key : Word → C
  source : Word → Word
  embed : Word → Word
  longer : ∀ x y : Word, x.length < y.length → (embed x).length < (embed y).length
  forced : ∀ w : Word, w.length=n → ∀ i < n, ∀ b : Bool,
    w.take i ++ [b] <+: w → Forced (source w,embed (w.take i)) b
  refines : ∀ w : Word, w.length=n → ∀ i < n, ∀ j < n,
    key (w.take i) = key (w.take j) → ∀ b,
    obs (startAt (child (source w,embed (w.take i)) false) b) =
    obs (startAt (child (source w,embed (w.take j)) false) b)

variable {C Y : Type} [Fintype C] [DecidableEq C] {n : ℕ} {obs : Page → Y}

def turns (m : ℕ) (obs : Page → Y) :=
  ∃ F : Word, ∃ p : Fin (m+1) → Word, StrictMono (fun j => (p j).length) ∧
    (∀ j, Forced (F,p j) (decide (j.val%2=1))) ∧
    (∀ i j b, obs (startAt (child (F,p i) false) b) = obs (startAt (child (F,p j) false) b)) ∧
    ∀ i : Fin m, ∃ x : Y, ∃ u v : List Bool,
      Phys (startAt (child (F,p i.castSucc) false) false) u (startAt (child (F,p i.castSucc) false) true) ∧
      Phys (startAt (child (F,p i.succ) false) false) v (startAt (child (F,p i.succ) false) true) ∧
      Walk machine obs x (u++v.reverse) x ∧ (u++v.reverse).length%2=1

theorem weave (trial : Trial C Y n obs) (m : ℕ) (room : Fintype.card C * m < n) : turns m obs := by
  obtain ⟨w,len,c,t,incr,steps⟩ := Alternator.ribbon trial.key n m room
  let F := trial.source w
  let p (j : Fin (m+1)) := trial.embed (w.take (t j))
  let Q (j) := child (F,p j) false
  have strict : StrictMono (fun j => (p j).length) := by
    intro i j lt
    apply trial.longer
    simp only [List.length_take,len,min_eq_left (steps i).1.le,
      min_eq_left (steps j).1.le]
    exact incr lt
  have forced (i) : Forced (F,p i) (decide (i.val%2=1)) :=
    trial.forced w len _ (steps i).1 _ (steps i).2.2
  have same (i j) (b) : obs (startAt (Q i) b) = obs (startAt (Q j) b) :=
    trial.refines w len _ (steps i).1 _ (steps j).1 ((steps i).2.1.trans (steps j).2.1.symm) b
  refine ⟨F,p,strict,forced,same,?_⟩
  intro i
  obtain ⟨u,a,ha⟩ := Center.paths (Q i.castSucc)
  obtain ⟨v,b,hb⟩ := Center.paths (Q i.succ)
  have first := project a obs
  rw [same i.castSucc i.succ false,same i.castSucc i.succ true] at first
  refine ⟨_,u,v,a,b,join first (reverse (project b obs)),?_⟩
  have t1 := ha.trans ((forced i.castSucc).2 false)
  have t2 := hb.trans ((forced i.succ).2 false)
  simp only [Fin.val_castSucc,Fin.val_succ,eq_comm (a:=false),decide_eq_false_iff_not] at t1 t2
  rw [List.length_append,List.length_reverse]
  omega

theorem failure (trial : Trial C Y n obs) (room : Fintype.card C < n) : ¬ Bicolor machine obs := by
  obtain ⟨_,_,_,_,_,pairs⟩ := weave trial 1 (by simpa using room)
  obtain ⟨x,u,v,_,_,path,bad⟩ := pairs 0
  exact (iff_odd _ _).mpr ⟨x,_,path,bad⟩
end
end CausalPage
