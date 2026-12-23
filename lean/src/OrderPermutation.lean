import OrderSection

/-! Extend the order isomorphism to a permutation of ALL binary
addresses, including invalid strings, without identifying any
noncanonical tails. On the ten measured witnesses it is the identity. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Shores (span side payload)
open scoped Classical
noncomputable section

def perm : W → W
  | [] => []
  | [x] => [x]
  | [x,y] => [x,y]
  | x::b::c::r => if lamp (r.drop 2) then x::b::c::r else x::(!b)::(!c)::r

theorem length_perm (a : W) : (perm a).length=a.length := by
  rcases a with _|⟨x,_|⟨b,_|⟨c,r⟩⟩⟩
  · rfl
  · rfl
  · rfl
  rw [perm];split <;> rfl

theorem invol : Function.Involutive perm := by
  intro a
  rcases a with _|⟨x,_|⟨b,_|⟨c,r⟩⟩⟩
  · rfl
  · rfl
  · rfl
  rw [perm]
  cases h : lamp (r.drop 2) <;> simp [perm,h]

theorem lamp_short (a : W) : lamp (a.take 2)=lamp a := by
  rcases a with _|⟨x,_|⟨y,r⟩⟩
  · rfl
  · rfl
  cases x <;> cases y <;> rfl

theorem prefix7 (a : W) : perm (a.take 7)++a.drop 7=perm a := by
  rcases a with _|⟨x,_|⟨b,_|⟨c,r⟩⟩⟩
  · rfl
  · rfl
  · rfl
  change perm (x::b::c::r.take 4)++r.drop 4=_
  have t : (r.take 4).drop 2=(r.drop 2).take 2 := by rw [List.drop_take]
  rw [perm,perm,t,lamp_short];split <;> simp

theorem perm_fp : perm∈FP := by
  have h := mem_FP_of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const 7))
    (L:=7) (fun _ => List.length_take_le _ _) perm
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP h (drop_mem_FP id_mem_FP (UnaryFn.const 7)))
    (fun a => prefix7 a)

theorem tag_flip (d : Bool) (r : W) : perm (tag d r)=tag (!d) r := by
  rw [tag,tag]
  rw [perm,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero]
  cases d <;> cases h : lamp r <;> rfl

theorem valid {d : Bool} {z a : W} (p : Thread.candidate (code d z) a)
    (t : side a=true) :
    perm a=carry (!d) a ∧ Thread.candidate (code (!d) z) (perm a) ∧ side (perm a)=true := by
  have e : perm a=carry (!d) a := by
    let r := a.drop 5
    have h : a=tag d r := exact_tag p t
    rw [h,restored,tag_flip]
  exact ⟨e,e.symm ▸ (send p).1,by rw [e,at_head,t]⟩

theorem probe (d : Bool) (z a : W) :
    Positive.witness (code d z) (Positive.Lap.probe (code d z)) a ↔
    Positive.witness (code (!d) z) (Positive.Lap.probe (code (!d) z)) (perm a) := by
  have forward (i : Bool) (u : W) :
      Positive.witness (code i z) (Positive.Lap.probe (code i z)) u →
      Positive.witness (code (!i) z) (Positive.Lap.probe (code (!i) z)) (perm u) := by
    intro q
    obtain ⟨_,t,_⟩ := (at_probe _ _).mp q
    obtain ⟨_,c,h⟩ := valid (d:=i) q.2.1 t
    have n : perm u≠Shores.repeated (code (!i) z) false := by
      intro e;rw [e,Shores.repeated_side] at h;contradiction
    exact (at_probe _ _).mpr ⟨c.1,h,(c.2.resolve_left n).2⟩
  refine ⟨forward d a,fun q => ?_⟩
  have f := forward (!d) _ q
  rwa [Bool.not_not,invol a] at f

theorem fixed_name (z : W) (i : ℕ) : perm (name z i)=name z i := by
  have h (w : W) : perm (Shape.encode (span (code false z)) (true::true::true::w))=
      Shape.encode (span (code false z)) (true::true::true::w) := by
    simp only [Shape.encode,doubleBits_cons,List.cons_append];rfl
  cases i with
  | zero => exact h []
  | succ i => exact h _

end
end KnotRoundTrip.Next.Spot.Ordered
