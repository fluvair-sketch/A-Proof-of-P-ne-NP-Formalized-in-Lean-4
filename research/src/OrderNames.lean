import OrderWords

/-! The address order uses the actual pairFst decoder. Either
possible stopping delimiter, arbitrary unused suffixes and the
false-side fallback are retained. No canonical-name assumption. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (candidate)
open Shores (payload span side)
open scoped Classical
noncomputable section

def lamp (r : W) := Assignment.get (pairFst r) 0
def tag (d : Bool) (r : W) :=
  let a := if d then true else lamp r
  true::a::a::true::true::r
def carry (d : Bool) (a : W) := if side a then tag d (a.drop 5) else a

theorem read (d : Bool) (r : W) :
    payload (tag d r)=(if d then true else lamp r)::true::pairFst r := by
  cases d <;> cases e : lamp r <;> simp [tag,e,payload,pairFst]
theorem cross (r : W) : payload (tag true r)=move (payload (tag false r)) := by
  rw [read,read,move]
  change true::true::pairFst r=
    if lamp r=true then lamp r::true::pairFst r else Thread.flip (lamp r::true::pairFst r)
  cases lamp r <;> rfl

theorem withPrefix (u : W) (a : Bool) (h : pairFst u=a::true::(pairFst u).drop 2) :
    ∃ r, u=a::a::true::true::r ∧ pairFst u=a::true::pairFst r := by
  let v := (pairFst u).drop 2
  let r := doubleBits v++tailBits u
  have key : pairFst r=v := by unfold r;rw [read_all,(factor u).2,List.append_nil]
  refine ⟨r,?_,by rw [key];exact h⟩
  have t := (factor u).1
  change pairFst u=a::true::v at h
  rw [h,doubleBits_cons,doubleBits_cons] at t
  exact t.symm

theorem exact_tag {d : Bool} {z a : W} (p : candidate (code d z) a) (t : side a=true) :
    a=tag d (a.drop 5) := by
  have ne : a≠Shores.repeated (code d z) false := by
    intro e;rw [e,Shores.repeated_side] at t;contradiction
  have h := labels d (p.2.resolve_left ne).2
  rcases a with _|⟨b,u⟩
  · contradiction
  change b=true at t;subst b
  let a := Assignment.get (pairFst u) 0
  have e : pairFst u=a::true::(pairFst u).drop 2 := by
    have v : Assignment.get (pairFst u) 1=true := h.1
    unfold a
    generalize pairFst u=l at *
    rcases l with _|⟨r,_|⟨s,t⟩⟩
    · contradiction
    · contradiction
    change s=true at v;subst s;rfl
  obtain ⟨r,y,q⟩ := withPrefix u a e
  have eq : a=if d then true else lamp r := by
    have w : a=if d then true else Assignment.get (pairFst u) 2 := h.2
    rw [q] at w;exact w
  rw [y]
  change true::a::a::true::true::r=tag d r
  rw [tag,eq]

theorem on_tag (z r : W) :
    candidate (code false z) (tag false r) ↔ candidate (code true z) (tag true r) := by
  have spec (d : Bool) : candidate (code d z) (tag d r) ↔
      (tag d r).length=span (code d z) ∧ ThreeSAT.Witness (code d z) (payload (tag d r)) := by
    have n : tag d r≠Shores.repeated (code d z) false := by
      intro e;have t : side (tag d r)=true := rfl
      rw [e,Shores.repeated_side] at t;contradiction
    rw [candidate,or_iff_right n,and_iff_right (show side (tag d r)=true from rfl)];rfl
  rw [spec,spec,cross,transformed,span,span,len,len]
  exact Iff.rfl

theorem restored (d e : Bool) (r : W) : carry d (tag e r)=tag d r := rfl

theorem send {d : Bool} {z a : W} (p : candidate (code d z) a) :
    candidate (code (!d) z) (carry (!d) a) ∧ carry d (carry (!d) a)=a := by
  by_cases t : side a=true
  · let r := a.drop 5
    have h : a=tag d r := exact_tag p t
    rw [h] at p ⊢
    rw [restored,restored,and_iff_left rfl]
    cases d
    · exact (on_tag z r).mp p
    exact (on_tag z r).mpr p
  have e := p.2.resolve_right (fun v => t v.1)
  have same : a=Shores.repeated (code (!d) z) false := by
    rw [e,Shores.repeated,Shores.repeated,span,span,len,len]
  rw [carry,ite_eq_right t,carry,ite_eq_right t]
  exact ⟨same.symm ▸ Thread.fallback _,rfl⟩

end
end KnotRoundTrip.Next.Spot.Ordered
