import CirclesCycle

/-! The whole family is handled by the same rule as the earlier
one-bit example. The logarithm coordinates do not need to be
enumerated by that rule. The public gate remains reliable on
every other board. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}

open Fold (anchor review delay exactAt improves choose)
open Fold.Leaf (shifted)

theorem detected (m : ℕ) (d : Bool) : improves (panel m d) ↔ d=true := by
  refine ⟨fun p => (transition _ _).mp (Fold.genuine p),?_⟩
  rintro rfl
  let z := panel m true
  have h : Expand.valid true z (fun _ => true) := by
    refine ⟨by simp [Square.rule],fun _ => rfl,.inl rfl,?_⟩
    rw [show challenge z=matrix m true from recover _ _]
    exact Fold.Row.load _ (good _) _
  have u := Chambers.full (Expand.combine (highest (clean_at m true)) h (fun _ _ _ _ => rfl))
  rw [improves,emit,Inside.Channel.truth (Expand.shape _ _),Fold.trial_length,
    ←CNF.evalTotal_get_internal]
  refine ⟨(Fold.aligned _ _).ge,?_⟩
  change CNF.evalTotal (Assignment.get (Assignment.ofFn (L z) (Fold.trialAt z))) (Expand.form true z)=true
  rw [←Fold.aligned true z,Filling.writes]
  exact u.2

theorem optimal (m : ℕ) (d : Bool) : Thread.best (emit true (panel m d)) (choose (panel m d)) :=
  (Fold.right _).mpr ((transition _ _).trans (detected _ _).symm).mp
theorem equal_length (m : ℕ) (d i : Bool) :
    (emit i (panel m d)).length=(emit i (panel m false)).length := by
  have n : N (panel m d)=N (panel m false) := (count _ _).trans (count _ _).symm
  have f : Overall.best (panel m d) = Overall.best (panel m false) := by
    funext j;rw [Overall.best,Overall.best,panel,panel,(Fold.Leaf.columns _ _).2,
      (Fold.Leaf.columns _ _).2]
  have q (j : ℕ) : shifted (core (challenge (panel m d))) j =
      shifted (core (challenge (panel m false))) j := by
    rw [recover,recover,matrix,matrix,Fold.Row.formula,Fold.Row.formula,
      ←List.append_assoc,←List.append_assoc]
    exact Fold.Leaf.core_size _ _ _
  rw [Fold.Leaf.code_size,Fold.Leaf.code_size,Fold.Leaf.root_size n,
    Fold.Leaf.same_links n f,n,Expand.piece,Expand.piece,
    Fold.Leaf.sum,Fold.Leaf.sum,Fold.Leaf.sum,Fold.Leaf.sum,q]

theorem common_address (m : ℕ) (d : Bool) : anchor (panel m d)=anchor (panel m false) := by
  have l : L (panel m d)=L (panel m false) := congrArg (·+1) (equal_length m d false)
  have h : Fold.top (panel m d)=Fold.top (panel m false) := by
    funext i;rw [Fold.top,Fold.top,join,join,count,count]
    rw [Overall.best,Overall.best,panel,panel,(Fold.Leaf.columns _ _).2,
      (Fold.Leaf.columns _ _).2]
  rw [anchor,anchor,ite_eq_left (clean_at _ _),ite_eq_left (clean_at _ _),
    Fold.key,Fold.key,span,span,equal_length m d false,Fold.ticket,Fold.ticket,l,h]

theorem payment {g : W → W} (b : ∀ x, Built x (g x)) (m : ℕ) (d : Bool) :
    let z := panel m d
    let x := emit true z
    exactAt g false Fold.initial z ∧ exactAt g true review z ∧
    (review z (anchor (panel m false))=false ↔ d=true) ∧
    price x (g x) (delay z)=(if d then 3 else 1) ∧
    (d=true → discarded x (g x) (delay z)={anchor (panel m false)}) := by
  have k := Fold.current b (optimal m d)
  have e := Fold.Row.one b _ d (transition m d) k.2.1
  refine ⟨Fold.previous b _,k,?_,?_,?_⟩
  · rw [←common_address m d,←Bool.not_eq_true]
    exact (not_congr (Fold.answer _)).trans (not_not.trans (detected _ _))
  · rw [Plain.amount (b _),e];cases d <;> simp
  intro h;rw [e,ite_eq_left h,common_address m d]
end
end KnotRoundTrip.Next.Overall.Circles
