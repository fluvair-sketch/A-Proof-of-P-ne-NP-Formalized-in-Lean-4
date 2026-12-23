import RepeatProgram

/-! An active split of (x OR NOT x OR NOT x) forces the first
split wire to NOT x, independent of the other clauses. No
witness bit is being assumed equal to a named internal state. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

open Overall.Expand (family start)
def valid (a : TotalAssignment) (i : ℕ) (φ : CNF) :=
  CNF.evalTotal a (CNF.to3Aux i (family φ)).1=true

theorem first (h : valid a i (copy j::φ)) (u : a 3=true) (v : a 2=true) :
    a i=(!a (j+6)) ∧ valid a (i+2) φ := by
  rw [valid,copy,Overall.Expand.split] at h
  refine ⟨?_,h.2.2.2⟩
  obtain ⟨x,y,z,_⟩ := h
  simp only [Lit.mapVar,Lit.pos,Lit.negVar,Lit.evalTotal,beq_iff_eq] at x y z
  cases p : a (j+6) <;> simp_all

theorem run (h : valid a i (List.replicate r (copy j) ++ φ)) (u : a 3=true) (v : a 2=true) :
    valid a (i+2*r) φ ∧ ∀ k<r, a (i+2*k)=(!a (j+6)) := by
  induction r generalizing i with
  | zero => exact ⟨by simpa using h,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append] at h
    obtain ⟨x,t⟩ := first h u v
    obtain ⟨b,g⟩ := ih t
    refine ⟨by rw [show i+2*(r+1)=i+2+2*r by omega];exact b,?_⟩
    rintro (_|k) l
    · exact x
    rw [show i+2*(k+1)=i+2+2*k by omega];exact g k (by omega)

theorem repeat_ok (h : valid a i (stream n r ++ φ)) (u : a 3=true) (v : a 2=true) :
    valid a (i+2*(n*r)) φ ∧ ∀ j<n, ∀ k<r, a (i+2*(j*r+k))=(!a (j+6)) := by
  induction n generalizing φ with
  | zero => exact ⟨by simpa [stream] using h,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ n ih =>
    have e : stream (n+1) r=stream n r ++ List.replicate r (copy n) := by
      rw [stream,stream,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [e,List.append_assoc] at h
    obtain ⟨t,f⟩ := ih h
    obtain ⟨q,g⟩ := run t u v
    refine ⟨by rw [Nat.succ_mul n r,Nat.mul_add,←Nat.add_assoc];exact q,?_⟩
    intro j b k l
    rcases Nat.lt_succ_iff_lt_or_eq.mp b with b|rfl
    · exact f _ b _ l
    rw [Nat.mul_add,←Nat.add_assoc];exact g k l

theorem genuine (h : valid a i φ) (u : a 3=true) (v : a 2=true) :
    CNF.evalTotal (skip 6 a) φ=true :=
  (Overall.Expand.test _ _).mp (CNF.evalTotal_to3Aux_sound_internal a i (family φ) h) u v

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
