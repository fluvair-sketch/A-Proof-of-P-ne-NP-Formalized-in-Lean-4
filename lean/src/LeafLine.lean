import LeafColumns
import LeafPublic

/-! Exact current-board description of the preceding and succeeding
intersection of observations and histories. The second column has
not been restricted in the set of legal competitors. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

theorem dims (s : z∈Row.legal) : z.length=12+3*N z := by
  obtain ⟨x,rfl⟩ := s
  rw [word_size,scale]

theorem six (h : canonical z) :
    stride z<N z ∧ (part z).length=stride z ∧ N z=stride z+6 := by
  have v := h.2.2.2.1
  simp only [stride,part,List.length_take,←show N z=(col false z).length from rfl]
  omega

theorem spatial (h : canonical z) :
    stop z<z.length ∧ z.take (stop z)=preamble++doubleBits (part z) ∧
      z[stop z]?=some (sign z) := by
  have r := (canonical_iff z).mp h
  have k := (six h).1
  refine ⟨by rw [dims r.1,stop,place];omega,?_⟩
  have v := take_col (col false z) (col true z) k
  rw [←h.1] at v
  exact v

theorem before (M : TM k) (h : canonical z) :
    y∈candidates M Row.legal z (stop z) ↔ canonical y ∧ part y=part z := by
  rw [Cache.intersection M _ (spatial h).1.le]
  have j := (canonical_iff z).mp h
  constructor
  · rintro ⟨s,l,e⟩
    have a : N y=N z := by rw [dims s,dims j.1] at l;omega
    have q := (canonical_iff _).mpr ⟨s,j.2.trans_eq a.symm⟩
    have b : stop z=stop y := by rw [stop,stop,stride,stride,a]
    rw [(spatial h).2.1,b,(spatial q).2.1] at e
    exact ⟨q,dbl (List.append_cancel_left e.symm)⟩
  rintro ⟨q,e⟩
  have s := ((canonical_iff _).mp q).1
  have t := (six q).2.1.symm.trans ((congrArg List.length e).trans (six h).2.1)
  have n : N y=N z := by rw [(six q).2.2,(six h).2.2,t]
  refine ⟨s,by rw [dims j.1,dims s,n],?_⟩
  have b : stop z=stop y := by rw [stop,stop,t]
  rw [(spatial h).2.1,b,(spatial q).2.1,e]

theorem after (M : TM k) (h : canonical z) :
    y∈candidates M Row.legal z (stop z+1) ↔
      (canonical y ∧ part y=part z) ∧ sign y=sign z := by
  have k := (spatial h).1
  constructor
  · intro q
    have r := (before M h).mp (monotone M k (Nat.le_succ _) q)
    have t := (six r.1).2.1.symm.trans ((congrArg List.length r.2).trans (six h).2.1)
    have b : stop z=stop y := by rw [stop,stop,t]
    rw [Cache.intersection M _ k] at q
    have e := congrArg (fun v => v[stop z]?) q.2.2
    simp only [List.getElem?_take,ite_eq_left (Nat.lt_succ_self _)] at e
    rw [(spatial h).2.2,b,(spatial r.1).2.2] at e
    exact ⟨r,Option.some.inj e.symm⟩
  rintro ⟨r,q⟩
  have t := (six r.1).2.1.symm.trans ((congrArg List.length r.2).trans (six h).2.1)
  have b : stop z=stop y := by rw [stop,stop,t]
  have v := (before M h).mpr r
  rw [Cache.intersection M _ k.le] at v
  rw [Cache.intersection M _ k]
  refine ⟨v.1,v.2.1,?_⟩
  have a : stop z<y.length := k.trans_eq v.2.1
  have f : z[stop z]=y[stop z] := by
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem k,←List.getElem?_eq_getElem a,
      (spatial h).2.2,b,(spatial r.1).2.2,q]
  rw [List.take_succ_eq_append_getElem k,List.take_succ_eq_append_getElem a,v.2.2,f]

theorem readback (p : W) (d : Bool) :
    part (publicBoard p d)=p ∧ sign (publicBoard p d)=d := by
  have e : stride (publicBoard p d)=p.length := by rw [stride,count_at];omega
  rw [part,sign,e,(columns _ _).1,List.take_left,Assignment.get,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl⟩

theorem phase_here (h : canonical z) : phase z ↔ col false z∈SAT.language :=
  (intrinsic ((canonical_iff _).mp h).1).trans (and_iff_right h.2.2.1)
theorem actual_phase (p : W) (d : Bool) :
    phase (publicBoard p d) ↔ p++ending d∈SAT.language := by
  rw [phase_here (valid _ _),(columns _ _).1]
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
