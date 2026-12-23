import OrderNames

/-! A uniform order isomorphism on the native candidate sets.
For legal names, comparisons in either direction are unchanged,
including strict comparisons and the rank-maximal condition. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Thread (candidate best)
open Shores (side payload span)
open scoped Classical
noncomputable section
variable {a b u v z : W} {d : Bool}

theorem lamp_iff (u : W) : lamp u=true ↔ ∃ t, u=true::true::t := by
  rcases u with _|⟨a,_|⟨b,u⟩⟩
  · exact iff_of_false Bool.false_ne_true (by simp)
  · cases a <;> exact iff_of_false Bool.false_ne_true (by simp)
  cases a <;> cases b <;> simp [lamp,pairFst,Assignment.get]

theorem next_one (h : true::u≤v) : ∃ t, v=true::t ∧ u≤t := by
  cases v with
  | nil => exact (not_le_of_gt (show ([] : W)<true::u from List.Lex.nil) h).elim
  | cons i v =>
    rcases Resize.first h with t|⟨e,q⟩
    · have v : i≤true := by cases i <;> decide
      exact (not_lt_of_ge v t).elim
    exact ⟨v,by rw [e],q⟩

theorem high (h : u≤v) (t : lamp u=true) : lamp v=true := by
  obtain ⟨r,rfl⟩ := (lamp_iff _).mp t
  obtain ⟨s,rfl,q⟩ := next_one h
  obtain ⟨t,rfl,_⟩ := next_one q
  exact (lamp_iff _).mpr ⟨_,rfl⟩

theorem mono (d : Bool) (h : u≤v) : tag d u≤tag d v := by
  let f := fun x => if d then true else lamp x
  change true::f u::f u::true::true::u ≤ true::f v::f v::true::true::v
  by_cases e : f u=f v
  · rw [e]
    exact Shape.prepend_le (Shape.prepend_le (Shape.prepend_le (Shape.prepend_le
      (Shape.prepend_le h))))
  have l : f u < f v := by
    have t : f u=true → f v=true := by cases d;exact high h;exact fun _ => rfl
    exact (by decide : ∀ a b : Bool, a≠b → (a=true → b=true) → a<b) _ _ e t
  exact le_of_lt (List.Lex.cons (List.Lex.rel l))

theorem ordered (d : Bool) : tag d u≤tag d v ↔ u≤v := by
  refine ⟨fun t => ?_,mono d⟩
  by_contra! q
  have e := le_antisymm t (mono d q.le)
  exact q.ne' (congrArg (List.drop 5) e)

theorem at_head (d : Bool) (a : W) : side (carry d a)=side a := by
  rw [carry]
  split
  · rename_i h;exact h.symm
  rfl

theorem reflect_order (p : candidate (code d z) a) (q : candidate (code d z) b) :
    carry (!d) a≤carry (!d) b ↔ a≤b := by
  have len (v : W) (r : candidate (code d z) v) : 0<v.length := by rw [r.1,span];omega
  have pos (v : W) (r : candidate (code d z) v) : 0<(carry (!d) v).length := by
    rw [(send r).1.1,span];omega
  cases l : side a <;> cases r : side b
  · simp [carry,l,r]
  · exact iff_of_true (Thread.preferred ((at_head _ _).trans l)
      ((at_head _ _).trans r) (pos _ p)).le (Thread.preferred l r (len _ p)).le
  · exact iff_of_false (not_le_of_gt (Thread.preferred ((at_head _ _).trans r)
      ((at_head _ _).trans l) (pos _ q))) (not_le_of_gt (Thread.preferred r l (len _ q)))
  let x := a.drop 5
  let y := b.drop 5
  have h : a=tag d x := exact_tag p l
  have k : b=tag d y := exact_tag q r
  rw [h,k,restored,restored,ordered,ordered]

theorem maximal (p : best (code d z) a) : best (code (!d) z) (carry (!d) a) := by
  refine ⟨(send p.1).1,fun b q => ?_⟩
  obtain ⟨t,h⟩ := send q
  rw [Bool.not_not] at t h
  have r := (reflect_order t p.1).mpr (p.2 _ t)
  rwa [h] at r

theorem uniform (d : Bool) : carry d∈FP := by
  have f := drop_mem_FP id_mem_FP (UnaryFn.const 5)
  have test := FPPred.getBit (mem_FP_comp f pairFst_mem_FP) (UnaryFn.const 0)
  have b : FPPred (fun x => (if d then true else lamp (x.drop 5))=true) := by
    cases d
    · exact test
    exact FPPred.const (true=true)
  have t := Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (Cobham.appendFn_mem_FP b.flag_mem_FP (Cobham.appendFn_mem_FP b.flag_mem_FP
      (Cobham.appendFn_mem_FP (constFn_mem_FP [true,true]) f)))
  have k : (fun a => tag d (a.drop 5)) ∈ FP := by
    refine mem_FP_of_eq t fun x => ?_
    let y := if d then true else lamp (x.drop 5)
    have e : decide (y=true)=y := by simp
    change [true]++([decide (y=true)]++([decide (y=true)]++([true,true]++x.drop 5)))=_
    rw [e];rfl
  exact (Shores.side_fp id_mem_FP).ite_mem_FP k id_mem_FP

end
end KnotRoundTrip.Next.Spot.Ordered
