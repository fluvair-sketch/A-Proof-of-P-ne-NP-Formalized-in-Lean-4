import FoldGeometry

/-! The XY face, hidden Z and one spare axis are literal entries
of the new whole-board formula. Every corner along the stated
continuous path extends via the SAME high solution of the core. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}
open Flags (clamp)
open Spot.Ordered.Screen (advance angular xy xy_c slide)
open Square (Pair)

open Spot (spare)
def mold (z : W) (a : TotalAssignment) (p : Space) : Space := fun i =>
  if i<N z then draw (Overall.best z) i else
  let j := i-N z
  if j<3 then p j else if j<5 then 1 else if j=5 then p (spare z) else draw a j

theorem mold_c (z : W) (a : TotalAssignment) : Continuous (mold z a) := by
  apply continuous_pi;intro i
  dsimp only [mold];split_ifs <;> first | exact continuous_const | exact continuous_apply _
theorem emit_prefix (z : W) (a : TotalAssignment) (p : Space) (t : i<N z) :
    mold z a p i=draw (Overall.best z) i := ite_eq_left t
theorem emit_local (z : W) (a : TotalAssignment) (p : Space) (i : ℕ) :
    mold z a p (i+N z)=
      if i<3 then p i else if i<5 then 1 else if i=5 then p (spare z) else draw a i := by
  rw [mold,ite_eq_right (not_lt_of_ge (Nat.le_add_left _ _)),Nat.add_sub_cancel]
theorem coords (z : W) (a : TotalAssignment) (p : Space) (l : i<3) :
    localAt z (mold z a p) i=p i := by rw [localAt,emit_local,ite_eq_left l]
theorem mark (z : W) (a : TotalAssignment) (p : Space) :
    mold z a p (5+N z)=p (spare z) := by rw [emit_local];rfl
theorem high_bit (z : W) (a : TotalAssignment) (p : Space) :
    mold z a p (3+N z)=1 := by rw [emit_local];rfl
theorem true_prefix (z : W) (a : TotalAssignment) (p : Space) :
    display z (mold z a p)=target z := by
  funext i
  rw [display,target,high_bit]
  split
  · exact emit_prefix _ _ _ (by assumption)
  rfl
theorem unit_mold (z : W) (a : TotalAssignment) (h : unit p) : unit (mold z a p) := by
  intro i
  dsimp only [mold,draw]
  split_ifs <;> first | exact h _ | exact ⟨le_rfl,zero_le_one⟩ | exact ⟨zero_le_one,le_rfl⟩

theorem fits (v : datum z a) (h : clean z) (q : unit p)
    (e : Square.permitted d (p 2) (p 1) (p 0)) : mold z a p∈chamber d z := by
  refine ⟨⟨unit_mold _ _ q,fun b t => ?_⟩,true_prefix _ _ _⟩
  have c (i) (k : i<N z) : b i= Overall.best z i :=
    Chambers.Geo.agree t i (emit_prefix _ _ _ k)
  have u (i) (l : 6≤ i) : inside z b i=a i := by
    have k := t (i+N z)
    rw [emit_local,ite_eq_right (by omega : ¬i<3),ite_eq_right (by omega : ¬i<5),
      ite_eq_right (by omega : i≠5),draw] at k
    cases e : a i
    · exact k.1 (by rw [e];rfl)
    exact k.2 (by rw [e];rfl)
  have p0 : inside z b 3=true := (t _).2 (high_bit _ _ _)
  have g : Square.rule d (inside z b 0) (inside z b 1) (inside z b 2) := by
    refine Square.evaluation (p:=localAt z (mold z a p)) ?_ (fun i => t (i+N z))
    rw [coords _ _ _ (by decide : 2<3),coords _ _ _ (by decide : 1<3),
      coords _ _ _ (by decide : 0<3)];exact e
  refine (exactly _ _ _).mpr ⟨?_,Overall.transfer (highest h) c,
      family a v u p0 g,fun _ _ => c⟩
  intro i k
  have l := room z
  have t0 := u (i-N z) (by omega)
  rw [later,Nat.sub_add_cancel (by omega : N z≤ i),v.2.2.2 _ (by omega)] at t0
  exact t0

theorem same_projection (z : W) (a : TotalAssignment) (p : Space) :
    Square.ray (localAt z (mold z a p))=Square.ray p := by
  rw [Square.ray,Square.ray,coords _ _ _ (by decide : 2<3),coords _ _ _ (by decide : 1<3)]
theorem keeps_spare (z : W) (a : TotalAssignment) (h : mold z a p=mold z a q) :
    p (spare z)=q (spare z) := by rw [←mark z a p,←mark z a q,h]

def transport (z : W) (a : TotalAssignment) (v : Pair) := (mold z a v.1,mold z a v.2)
theorem transport_c (z : W) (a : TotalAssignment) : Continuous (transport z a) :=
  ((mold_c z a).comp continuous_fst).prodMk ((mold_c z a).comp continuous_snd)
theorem carries (h : datum z a) (v : clean z) {k : Pair} (s : Square.validAt d z k)
    (n : mold z a k.1≠mold z a k.2) : pairAt d z (transport z a k) :=
  ⟨fits h v s.1.1.1 (Square.allowed s.1.1),fits h v s.2.1.1.1 (Square.allowed s.2.1.1),n⟩
end
end KnotRoundTrip.Next.Overall.Fold
