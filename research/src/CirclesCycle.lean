import CirclesMap

/-! Global nonvanishing detectors and an identity matrix of
logarithmic advances, all on the same genuine fiber. The first
traveler's partner is also a legal, distinct traveler. -/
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

def turns (P : I → Space) (s : Label m) (n : ℤ) :=
  advance (probe s ∘ P) (angular (2*n))
def entry (s r : Label m) : ℤ := if s=r then 1 else 0
def path (m : ℕ) (a b : TotalAssignment) :=
  Fold.lap (panel m true) a b true true false
def loop (m : ℕ) (a b : TotalAssignment) (t : I) := (path m a b t).1
theorem meets (h : located s a) (b : TotalAssignment) (t : I) :
    agrees s (loop m a b t) := by
  intro j
  let z := panel m true
  let x := (Square.lap z b true true false t).1
  change Fold.mold z a x (pos m j)=_
  have k : pos m j=node j+6+N z := by rw [pos,show N z=size m from count _ _]
  rw [k,Fold.emit_local,ite_eq_right (by omega : ¬node j+6<3),
    ite_eq_right (by omega : ¬node j+6<5),ite_eq_right (by omega : node j+6≠5),draw,h]
theorem others (h : agrees s p) (q : r≠s) : weight r p=0 := by
  obtain ⟨i,u⟩ := Function.ne_iff.mp q
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [h i];cases e : s i <;> cases f : r i <;> simp [e,f] at u ⊢

theorem matrix_entry (h : located s a) (r : Label m) (b : TotalAssignment) :
    turns (loop m a b) r (entry r s) := by
  rw [turns,entry]
  by_cases e : r=s
  · subst r
    rw [ite_eq_left rfl,mul_one]
    have q : probe s ∘ loop m a b=Fold.value (panel m true) ∘ path m a b :=
      funext fun t => ray (own (meets h b t))
    rw [q];exact (Fold.angle _ _ _ _ _ _).1
  rw [ite_eq_right e,mul_zero,show angular 0=0 from by simp [angular]]
  have p : Continuous (loop m a b) := continuous_fst.comp (Fold.lap_c _ _ _ _ _ _)
  have f : loop m a b 1=loop m a b 0 := congrArg Prod.fst (Fold.closed _ _ _ _ _ _).symm
  have k := adv_slit ((continuous_probe r).comp p)
    (fun t => apart (others (meets h b t) e))
  simpa only [Function.comp_apply,f,sub_self] using k

theorem partner (m : ℕ) : ∃ b, Square.plant (panel m true) b := by
  have k := (transition m true).mpr rfl
  have h : Spot.on (panel m true) := by
    have f := ((Fold.Leaf.canonical_iff _).mp (actual m true)).1
    obtain ⟨x,v⟩ := f
    rw [←v] at k ⊢
    exact (Fold.start _).mp k
  exact Square.seed h

theorem basis (s : Label m) : ∃ P : I → Pair, Continuous P ∧ P 0=P 1 ∧
    (∀ t, Fold.pairAt true (panel m true) (P t)) ∧
    advance (Fold.separation (panel m true) ∘ P) (angular 2) ∧
    (∀ r : Label m, turns (fun t => (P t).1) r (entry r s)) ∧
    localAt (panel m true) (P 0).1 1=0 ∧ localAt (panel m true) (P 0).1 2=0 := by
  obtain ⟨a,v,q⟩ := prepare s
  obtain ⟨b,h⟩ := partner m
  let z := panel m true
  refine ⟨path m a b,Fold.lap_c _ _ _ _ _ _,Fold.closed _ _ _ _ _ _,
    Fold.operates v (clean_at m true) h _ _ _,(Fold.angle _ _ _ _ _ _).2,
    fun r => matrix_entry q r b,?_⟩
  change localAt z (Fold.mold z a (Square.lap z b true true false 0).1) 1=0 ∧
    localAt z (Fold.mold z a (Square.lap z b true true false 0).1) 2=0
  rw [Fold.coords _ _ _ (by decide : 1<3),Fold.coords _ _ _ (by decide : 2<3),
    _root_.Path.source]
  simp [Square.move,Square.route,Square.atX,Square.atY,Square.flip,Square.initial]
end
end KnotRoundTrip.Next.Overall.Circles
