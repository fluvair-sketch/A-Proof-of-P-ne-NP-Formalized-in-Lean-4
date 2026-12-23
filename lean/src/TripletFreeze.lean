import TripletVertex
import MeshBase

/-! Different adjacent SAT labels cannot be connected by cutting
through the interior of a filled face. The repeated header bits
must stay at a Boolean endpoint throughout the whole space. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

open Chambers.Geo (Space cube corner line along unit draw pick round agree finite_support)
open unitInterval
open scoped ContinuousMap
variable {p q : Space} {r : Label z}

theorem rigid (p : Space) (i : ℕ)
    (g : ∀ a, corner p a → (∀ j, j≠i → a j=pick p j) → a i=pick p i) :
    p i=draw (pick p) i := by
  by_cases e : p i=1
  · simp [draw,pick,e]
  have y : pick p i=false := decide_eq_false e
  rw [draw,ite_eq_right (show ¬pick p i=true from by simp [y])]
  by_contra h
  let a := Function.update (pick p) i true
  have k : a i=true := Function.update_self _ _ _
  have l (j) (u : j≠i) : a j=pick p j := Function.update_of_ne u _ _
  have t : corner p a := by
    intro j
    by_cases w : j=i
    · subst j;exact ⟨fun f => (h f).elim,fun _ => k⟩
    rw [l j w]
    exact round p j
  have z := g a t l
  rw [k,y] at z;contradiction

theorem source_bit (h : p∈cube (joint z)) (j : Fin (Tandem.span z)) (i : Fin 3) :
    p (addr z (varAt z j i))=draw (pick p) (addr z (varAt z j i)) := by
  apply rigid
  intro a k e
  have u (v) (l : corner p v) : v (field z false j.val i 0)=v (addr z (varAt z j i)) :=
    tied (h.2 v l).2 false j i 0
  exact (u a k).symm.trans ((e _ (distinct z false j i 0)).trans (u _ (round p)))

theorem wire_bit (h : p∈cube (joint z)) (b : Bool) (j : Fin (Tandem.span z))
    (i : Fin 3) (k : Fin 5) :
    p (field z b j.val i k)=draw (pick p) (field z b j.val i k) := by
  apply rigid
  intro a c e
  rw [tied (h.2 a c).2 b j i k,tied (h.2 _ (round p)).2 b j i k,
    e _ (distinct z b j i k).symm]

theorem pinned (h : p∈cube (joint z)) (g : corner p u) :
    label z u=label z (pick p) := by
  funext j i
  exact agree g _ (source_bit h j i)

theorem interval (h : p∈cube (joint z)) (k : q∈cube (joint z))
    (e : label z (pick p)=label z (pick q)) (t : I) :
    line p q t∈cube (joint z) ∧ label z (pick (line p q t))=label z (pick p) := by
  obtain ⟨a,b⟩ := along h.1 k.1 t
  have l (v) (v₀ : corner (line p q t) v) : label z v=label z (pick p) := by
    funext j i
    apply agree v₀ (addr z (varAt z j i))
    have y : pick p (addr z (varAt z j i))=pick q (addr z (varAt z j i)) :=
      congrFun (congrFun e j) i
    have u := source_bit h j i
    exact (b _ (by rw [u,source_bit k j i,draw,draw,y])).trans u
  refine ⟨⟨a,fun v c => ⟨?_,?_⟩⟩,l _ (round _)⟩
  · intro i r
    have u := finite_support h i r
    exact (c i).1 ((b _ (u.trans (finite_support k _ r).symm)).trans u)
  refine right (h.2 _ (round p)).2 ?_ (l v c) ?_
  · intro i r
    rcases Subdivision.inherit_bit b c i with ⟨w,m,f⟩|⟨w,m,f⟩
    · rw [f];exact ((together z _).mp (h.2 w m).2).1 i r
    rw [f];exact ((together z _).mp (k.2 w m).2).1 i r
  intro d j u i r
  let w : Fin (Tandem.span z) := ⟨j,u⟩
  have f := wire_bit h d w i r
  have x : pick p (addr z (varAt z w i))=pick q (addr z (varAt z w i)) :=
    congrFun (congrFun e w) i
  apply agree c
  have y : pick p (field z d w.val i r)=pick q (field z d w.val i r) := by
    rw [tied (h.2 _ (round p)).2 d w i r,tied (k.2 _ (round q)).2 d w i r,x]
  have z₀ : p (field z d w.val i r)=q (field z d w.val i r) := by
    rw [f,wire_bit k d w i r,draw,draw,y]
  exact (b _ z₀).trans f

end
end KnotRoundTrip.Next.Shore.Triplet
