import FiberUniform

/-! A concrete free coordinate. The address after dropping the first
bit has odd length. pairFst reads complete pairs, so its final bit is
irrelevant to the decoded certificate. Lexicographic maximality pins
this unused bit on the only vacancy. -/
namespace BarrierRoundTrip.Thread.Hem
open Complexity
open Stars (W vertex live)
open Shores (side span repeated payload)
open scoped Classical
noncomputable section

def addr (c : Bool) (p : W) (d : Bool) := c :: (p ++ [d])

theorem apart (a : W) (size : 2 ≤ a.length) :
    ∃ c p d, a = addr c p d := by
  rcases a with _|⟨c,t⟩
  · contradiction
  induction t using List.reverseRecOn with
  | nil => contradiction
  | append_singleton p d _ => exact ⟨c,p,d,rfl⟩

@[simp] theorem first (c : Bool) (p : W) (d : Bool) : side (addr c p d)=c := rfl
@[simp] theorem last (c : Bool) (p : W) (d : Bool) : side (addr c p d).reverse=d := by
  simp only [addr,List.reverse_cons,List.reverse_append]
  rfl

@[simp] theorem size (c : Bool) (p : W) (d : Bool) : (addr c p d).length=p.length+2 := by
  simp [addr]

theorem pair_end (p : W) (a b : Bool) (even : p.length%2=0) :
    pairFst (p++[a])=pairFst (p++[b]) := by
  induction p using pairFst.induct with
  | case1 z ih =>
    simp only [List.length_cons] at even
    simp only [List.cons_append,pairFst,ih (by omega)]
  | case2 z ih =>
    simp only [List.length_cons] at even
    simp only [List.cons_append,pairFst,ih (by omega)]
  | case3 z h k =>
    rcases z with _|⟨i,_|⟨j,t⟩⟩
    · cases a <;> cases b <;> rfl
    · contradiction
    · cases i <;> cases j <;> first | rfl | exact (h t rfl).elim | exact (k t rfl).elim

theorem same_payload {p : W} (even : p.length%2=0) (a b c d : Bool) :
    payload (addr a p b) = payload (addr c p d) := pair_end p b d even

theorem bigger (c : Bool) (p : W) : addr c p false < addr c p true := by
  suffices h : ∀ t : W, t ++ [false] < t ++ [true] from h (c::p)
  intro t
  induction t with
  | nil => exact List.Lex.rel (by decide)
  | cons _ _ ih => exact List.Lex.cons ih

theorem even_part {x : W} {c d : Bool} {p : W} (q : addr c p d ∈ ports x) :
    p.length%2=0 := by
  have l := allowed.mp q
  rw [size,span] at l
  omega

/-- On the opposite diagonal we can even give the raw NP certificate
for the rival test: set the last bit to one. -/
theorem beats {x p : W} {c d : Bool} (q : addr c p d ∈ ports x) (diff : c≠d) :
    reject x (addr c p d) (addr c p true) := by
  by_cases ok : candidate x (addr c p d)
  · have on : c=true := by
      rcases ok.2 with h|v
      · have e := congrArg side h
        have f := congrArg (fun t : W => side t.reverse) h
        simp only [first,Shores.repeated_side] at e
        simp only [last,repeated,List.reverse_replicate] at f
        exact (diff (e.trans f.symm)).elim
      · exact v.1
    subst c
    cases d with
    | true => contradiction
    | false =>
      have cert := (answer_if : candidate x (addr true p false) →
        verifies x (addr true p false)) ok
      have len : (addr true p false).length=(addr true p true).length := by simp
      refine Or.inr ⟨⟨len.symm.trans ok.1,Or.inr ⟨rfl,?_⟩⟩,
        (leading_iff _ _ len).mpr (bigger true p)⟩
      rw [verifies,same_payload (even_part q) true true true false]
      exact cert
  · exact Or.inl ok
where
  answer_if (h : candidate x (addr true p false)) : verifies x (addr true p false) := by
    rcases h.2 with e|v
    · have s := congrArg side e
      rw [first,Shores.repeated_side] at s;contradiction
    · exact v.2

theorem clear {x y a : W} (b : Built x y) (q : a ∈ ports x)
    (diff : side a ≠ side a.reverse) : live y a := by
  obtain ⟨c,p,d,rfl⟩ := apart a (by rw [allowed.mp q,span];omega)
  rw [first,last] at diff
  have len : (addr c p true).length ≤ span x := by
    rw [← allowed.mp q];simp
  exact (b.2.2 _ ((b.2.1 _).mpr (allowed.mp q))).mpr
    ((beaten _ _).mpr ⟨_,len,beats q diff⟩)

theorem diagonal {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    side h = side h.reverse := by
  by_contra ne
  exact u.2 (clear b (Splice.ports_at b u).1 ne)

end
end BarrierRoundTrip.Thread.Hem
#print axioms BarrierRoundTrip.Thread.Hem.same_payload
#print axioms BarrierRoundTrip.Thread.Hem.beats
#print axioms BarrierRoundTrip.Thread.Hem.clear
#print axioms BarrierRoundTrip.Thread.Hem.diagonal
