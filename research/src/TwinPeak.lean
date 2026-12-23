import TwinLift

/-! The two different maxima are two labelled copies of ONE
middle maximum. A global proof uses no extra SAT oracle here. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shores (span payload)
open Thread (best)
open Register (origin)
open scoped Classical
noncomputable section
variable {m a : W}

theorem frame (m w : W) (i b : Bool) (len : w.length≤room m+extra m) :
    Shape.encode (span (text m i)) (b::true::w) =
      true::b::b::true::true::Resize.code (room m+extra m) w := by
  have e : size m=room m+extra m+1 := by have := capacity m;omega
  simp only [Shape.encode,Resize.code,span,length,List.length_cons,
    doubleBits_cons,List.cons_append]
  rw [show 2*size m+6-(2*(w.length+1+1)+3)=2*(room m+extra m-w.length)+1
      from ?_]
  omega

theorem original_code (m w : W) (h : w.length≤room m) :
    Shape.encode (span (centre m)) w=true::Resize.code (room m) w := by
  rw [show span (centre m)=2*room m+4 by unfold span room;omega]
  exact Resize.unframe _ h

theorem middle_sat (m : W) : centre m∈ThreeSAT.language ↔ m∈SAT.language :=
  (ThreeSAT.mem_language_iff_reduction_mem m).symm

theorem canonical {x a : W} (b : best x a) (yes : x∈ThreeSAT.language) :
    a≠origin x ∧ ThreeSAT.Witness x (payload a) ∧ a=Shape.encode (span x) (payload a) := by
  have ne : a≠origin x := by
    intro e
    have q := (Thread.answer b).1.mpr yes
    rw [e,origin,Shores.repeated_side] at q;contradiction
  exact ⟨ne,Shape.canonical b ne⟩

theorem compare {b i : Bool} {u : W} (hi : best (centre m) a)
    (yes : m∈SAT.language) (w : ThreeSAT.Witness (text m i) (b::true::u)) :
    Shape.encode (span (text m i)) (b::true::u)≤promote m i a := by
  obtain ⟨_,src,eq⟩ := canonical hi ((middle_sat m).mpr yes)
  obtain ⟨t,r,h⟩ := falls w
  have l : (payload a).length≤room m := ThreeSAT.witness_length_le _ _ src
  have p := hi.2 _ (Shape.accepted t)
  have save : Shape.encode (span (centre m)) (u.take (room m)) ≤
      Shape.encode (span (centre m)) (payload a) := p.trans_eq eq
  rw [original_code m _ (List.length_take_le _ _),original_code m _ l] at save
  have high := Resize.dominates _ _ l r (Resize.strip save)
  rw [frame m _ _ _ r,display m i i,grow,frame m _ _ _ (grow_size m l)]
  by_cases same : b=i
  · subst b
    exact Shape.prepend_le (Shape.prepend_le (Shape.prepend_le (Shape.prepend_le
      (Shape.prepend_le high))))
  obtain ⟨rfl,rfl⟩ := (by decide : ∀ a b : Bool, a≠b → (a=true → b=true) →
      a=false ∧ b=true) b i same h
  exact le_of_lt (List.Lex.cons (List.Lex.rel (by decide : false<true)))

theorem maximum (hi : best (centre m) a) (yes : m∈SAT.language) (i : Bool) :
    best (text m i) (promote m i a) := by
  obtain ⟨w,q,_⟩ := Thread.max_unique (text m i)
  obtain ⟨_,t,r⟩ := canonical q ((same_answer _ _).mpr yes)
  obtain ⟨b,u,v⟩ := split_payload t
  rw [v] at t r
  have le := r.trans_le (compare hi yes t)
  have accepted := promoted (canonical hi ((middle_sat m).mpr yes)).2.1 i
  exact (le_antisymm le (q.2 _ accepted)) ▸ q
end
end KnotRoundTrip.Next.Twin
