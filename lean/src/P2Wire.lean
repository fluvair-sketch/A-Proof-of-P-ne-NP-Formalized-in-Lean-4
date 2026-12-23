import P2Position
import P2Price

/-! Moving the charge at the original K15 address gives precisely
the two supports of the actual positive records. No separate assumption
about the number of tracks is needed. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Thread (Built Public candidate best ports allowed marked bit)
open Stars (W)
open Plain (price sound)
open BarrierRoundTrip.Positive (listed)
open Register (Gate)
open scoped Classical
noncomputable section
variable {g : W → W} {x a h : W} {D : Gate}

theorem read_before (b : Built x (g x)) (s : sound x (g x) (D x))
    :
    before (norm D) (anchor g) x a=true ↔ returned D x a := by
  rw [(swap g (norm D) x a).1,marked,active,Thread.missing b]
  have incl : best x a → selected D x a := fun m =>
    (yes01 _ _ _).mp (((obligatory b s).mpr m).1)
  rw [norm]
  by_cases top : best x a
  · simp [top,incl top]
  simp [top]

theorem read_after (g : W → W) (D : Gate) (x a : W) :
    after g (norm D) (anchor g) x a=true ↔ selected D x a := by
  rw [(swap g (norm D) x a).2.1,normalized]

theorem exactly (b : Built x (g x)) (s : sound x (g x) (D x)) (m : best x h) :
    (∀ a∈ports x,
      (before (norm D) (anchor g) x a=true ↔ track D x a true true) ∧
      (after g (norm D) (anchor g) x a=true ↔ track D x a false true)) ∧
    before (norm D) (anchor g) x h=false ∧ after g (norm D) (anchor g) x h=true ∧
    (∀ a∈ports x, a≠h →
      before (norm D) (anchor g) x a=after g (norm D) (anchor g) x a) ∧
    (∑ a∈ports x, bill (anchor g x a) (norm D x a)
      (norm D x a ^^ marked (g x) a))=price x (g x) (norm D x) := by
  have u := (obligatory b s).mpr m
  refine ⟨fun a _ => ⟨read_before b s,(read_after _ _ _ _).trans (yes01 _ _ _).symm⟩,
    Bool.eq_false_iff.mpr (fun t => u.2 ((read_before b s).mp t)),
    (read_after _ _ _ _).mpr ((yes01 _ _ _).mp u.1),?_,no_change _ _ _⟩
  intro a _ ne
  have other : ¬best x a := fun t => ne ((Thread.max_unique x).unique t m)
  apply Bool.eq_iff_iff.mpr
  rw [read_before b s,read_after,active,and_iff_left other]

theorem two_addresses (b : Built x (g x)) (s : sound x (g x) (D x)) :
    3≤price x (g x) (norm D x) ↔
      ∃ a c, selected D x a ∧ selected D x c ∧ a<c := by
  rw [(amounts b s).2.2.2]
  change 1 < (firstSet D x).card ↔ _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a,ma,c,mc,ne⟩
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨a,c,first_mem.mp ma,first_mem.mp mc,lt⟩
    exact ⟨c,a,first_mem.mp mc,first_mem.mp ma,gt⟩
  rintro ⟨a,c,ma,mc,lt⟩
  exact ⟨a,first_mem.mpr ma,c,first_mem.mpr mc,lt.ne⟩

/-- The two positive addresses yield a finite, checkable record
of the extra charge. For the smaller one, there is a legitimate
packet with every tag, including 11. -/
theorem two_packets (b : Built x (g x)) (s : sound x (g x) (D x)) :
    3≤price x (g x) (norm D x) ↔
    ∃ a c, packet D x a (Positive.self (pair x a)) ∧
      packet D x c (Positive.self (pair x c)) ∧
      packet D x a (Positive.pack a c) ∧ listed a (Positive.pack a c) true true := by
  rw [two_addresses b s]
  constructor
  · rintro ⟨a,c,v,t,l⟩
    have p := (Positive.packed x a c).mpr ⟨v.2.1,t.2,l.le⟩
    exact ⟨a,c,(first _ _ _).2.1.mp v,(first _ _ _).2.1.mp t,⟨v,p⟩,
      (Positive.mandatory p).2.2.2.mpr (by rw [(Positive.code _ _).1];exact l)⟩
  rintro ⟨a,c,v,t,p,h⟩
  have l := (Positive.mandatory p.2).2.2.2.mp h
  rw [(Positive.code _ _).1] at l
  exact ⟨a,c,v.1,t.1,l⟩

end
end KnotRoundTrip.Next.Reverse
