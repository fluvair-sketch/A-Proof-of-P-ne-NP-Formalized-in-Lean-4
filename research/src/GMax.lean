import GTruth
import WMixed

/-! The canonical encoding of the empty payload has an explicit
positive witness on every guarded formula. Its maximality is still
coNP-hard. No information about the unknown answer is passed to the
address constructor. -/
namespace KnotRoundTrip.Next.Guard
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best)
open Shores (span payload)
open scoped Classical
noncomputable section

def start (x : W) := Shape.encode (span x) []
theorem start_fp : start∈FP := by
  have r := Shores.span_fp.sub (UnaryFn.const 3)
  have h := Cobham.appendFn_mem_FP (constFn_mem_FP [true,true,false])
    (r.replicate_mem_FP true)
  exact h

theorem distinct (x : W) : start x ≠ Register.origin x := by
  intro e
  have q : Shores.side (start x)=true := rfl
  rw [e,Register.origin,Shores.repeated_side] at q;contradiction

theorem preset (z : W) :
    candidate (word z) (start (word z)) ∧
    Sign.normal (word z) (start (word z)) ∧
    ThreeSAT.Witness (word z) (payload (start (word z))) := by
  have t : candidate (word z) (start (word z)) := Shape.accepted (empty z)
  refine ⟨t,⟨t,.inr ?_⟩,?_⟩
  · rw [t.1,start,Shape.decoded]
  rw [start,Shape.decoded];exact empty _

theorem higher {x u : W} (sat : ThreeSAT.Witness x u)
    (b : Assignment.get u 0=true) : start x<Shape.encode (span x) u := by
  cases u with
  | nil => exact (Bool.false_ne_true b).elim
  | cons c u =>
    change c=true at b
    subst c
    unfold start Shape.encode
    rw [SAT.doubleBits_cons,List.cons_append,List.cons_append]
    exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide : false<true)))

theorem lower {x a : W} (n : ¬first x) (p : candidate x a) : a≤start x := by
  obtain ⟨l,e|⟨s,t⟩⟩ := p
  · rw [e]
    exact (Thread.preferred (Shores.repeated_side _ _) (show Shores.side (start x)=true from rfl)
      (by rw [Shores.repeated,List.length_replicate,span];omega)).le
  have no : Assignment.get (payload a) 0=false :=
    Bool.eq_false_iff.mpr fun h => n ⟨_,t,h⟩
  cases a with
  | nil => simp [span] at l
  | cons b a =>
    change b=true at s;subst b
    apply Shape.prepend_le
    apply Peak.upper 0 (span x-3) a _ no
    rw [List.length_cons] at l
    unfold span at *;omega

theorem top (z : W) : best (word z) (start (word z)) ↔ z∉SAT.language := by
  rw [← depends]
  constructor
  · rintro h ⟨v,p,q⟩
    exact not_lt_of_ge (h.2 _ (Shape.accepted p)) (higher p q)
  exact fun n => ⟨(preset z).1,fun _ p => lower n p⟩

theorem actual {g : W → W} (b : ∀ x, Thread.Built x (g x)) (z : W) :
    Shores.hole (g (word z)) (start (word z)) ↔ z∉SAT.language :=
  (Thread.missing (b _) _).trans (top z)

end
end KnotRoundTrip.Next.Guard
