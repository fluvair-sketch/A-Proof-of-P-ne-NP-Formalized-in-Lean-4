import CirclesReturn

/-! Every vector of integers occurs, based at a common point
of one and the same observed fiber. The witnesses are actual
finite concatenations of paths in that fiber. -/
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
open Square (Pair)
open Fold (cross)
open Spot.Ordered.Screen (xy xy_c advance angular adv_scale adv_const adv_slit adv_unique angular_inj)
variable {s r : Label m}

open Spot.Ordered.Screen (adv_stack)
abbrev Vector (m : ℕ) := Label m → ℤ
abbrev Tour (m : ℕ) := _root_.Path (basePoint m) (basePoint m)
def realizes (v : Vector m) :=
  ∃ P : Tour m, (∀ t, P t∈focus m) ∧ ∀ s, turns P s (v s)

theorem stays {u v w : Space} {P : _root_.Path u v} {Q : _root_.Path v w}
    (h : ∀ t, P t∈focus m) (k : ∀ t, Q t∈focus m) (t : I) :
    (P.trans Q) t∈focus m := by
  rw [_root_.Path.trans_apply]
  split
  · exact h _
  exact k _

theorem coordinate (s : Label m) : realizes (fun r => entry r s) := by
  obtain ⟨P,c,e,u,_,k,x,y⟩ := basis s
  obtain ⟨R,f,a⟩ := corridor (m:=m) (u 0).1 x y
  let Q : _root_.Path (P 0).1 (P 0).1 :=
    ⟨⟨fun t => (P t).1,continuous_fst.comp c⟩,rfl,congrArg Prod.fst e.symm⟩
  have s1 (t) : R.symm t∈focus m := f _
  have s2 (t) : Q t∈focus m := (u t).1
  refine ⟨(R.symm.trans Q).trans R,stays (stays s1 s2) f,fun r => ?_⟩
  have v : advance (probe r ∘ R) 0 := by
    rw [show probe r ∘ R=(fun _ => (1:ℂ)) from funext (a r)]
    exact adv_const one_ne_zero
  have q : advance (probe r ∘ Q) (angular (2*entry r s)) := k r
  have t := adv_stack _ _ R (adv_stack _ R.symm Q (Square.backward _ R v) q) v
  simpa only [turns,neg_zero,zero_add,add_zero] using t

theorem point (m : ℕ) : basePoint m∈focus m := by
  obtain ⟨P,u,_⟩ := coordinate (m:=m) (fun _ => false)
  exact P.source ▸ u 0

theorem zero (m : ℕ) : realizes (0 : Vector m) := by
  refine ⟨_root_.Path.refl _,fun _ => point m,fun s => ?_⟩
  have r : angular (2*(0:Vector m) s)=0 := by simp [angular]
  rw [turns,r];exact adv_const (never s (point m).1)

variable {u v : Vector m}
theorem plus (a : realizes u) (b : realizes v) : realizes (u+v) := by
  obtain ⟨P,h,p⟩ := a
  obtain ⟨Q,k,q⟩ := b
  refine ⟨P.trans Q,stays h k,fun s => ?_⟩
  have e : angular (2*(u+v) s)=angular (2*u s)+angular (2*v s) := by
    simp only [Pi.add_apply,angular,Int.cast_mul,Int.cast_add];ring
  rw [turns,e];exact adv_stack (probe s) P Q (p s) (q s)
theorem minus (a : realizes v) : realizes (-v) := by
  obtain ⟨P,h,p⟩ := a
  refine ⟨P.symm,fun _ => h _,fun s => ?_⟩
  have e : angular (2*(-v) s) = -angular (2*v s) := by
    simp only [Pi.neg_apply,angular,Int.cast_mul,Int.cast_neg];ring
  rw [turns,e];exact Square.backward (probe s) P (p s)

theorem natural (a : realizes v) (n : ℕ) : realizes (n • v) := by
  induction n with
  | zero => rw [zero_smul];exact zero _
  | succ n ih => rw [succ_nsmul];exact plus ih a
theorem integral (a : realizes v) (i : ℤ) : realizes (i • v) := by
  cases i with
  | ofNat n => simpa using natural a n
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul]
    apply minus
    simpa using natural a (n+1)

theorem all (v : Vector m) : realizes v := by
  let f := fun s : Label m => v s • (fun r => entry r s)
  have k (T : Finset (Label m)) : realizes (∑ s∈T, f s) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty];exact zero _
    | @insert s T h ih =>
      rw [Finset.sum_insert h];exact plus (integral (coordinate s) _) ih
  have e : ∑ s, f s=v := by
    funext r
    simp [f,Finset.sum_apply,entry]
  exact e ▸ k Finset.univ
end
end KnotRoundTrip.Next.Overall.Circles
