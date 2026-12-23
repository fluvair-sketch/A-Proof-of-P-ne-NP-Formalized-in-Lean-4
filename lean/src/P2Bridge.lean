import P2Braid
import P2Wire
import P2Hard
import VBridge
import QWeight

/-! A sufficient upstream condition at one finite level, computed
after fixing the gate. Both certificates concern actual nonfallback
positive addresses. No time equality or internal conservation law is
used to produce them. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public Built best)
open Register (Gate origin)
open Plain (price sound)
open Guard (start)
open JointLink (x0 y0)
open BarrierRoundTrip.Positive (listed self pack)
open scoped Classical
noncomputable section
attribute [local irreducible] Floor.print

variable {g f : W → W} {D : Gate} {x z : W}

structure Second (g : W → W) (D : Gate) (x a h : W) : Prop where
  primary : best x h
  ordered : a<h
  low : a≠origin x ∧ Sign.normal x a ∧ ThreeSAT.Witness x (Shores.payload a)
  high : h≠origin x ∧ Sign.normal x h ∧ ThreeSAT.Witness x (Shores.payload h)
  both : packet D x a (self (pair x a)) ∧ packet D x h (self (pair x h))
  paid : packet D x a (pack a h) ∧ listed a (pack a h) true true
  gap : missing D x h
  atPeak : before (norm D) (anchor g) x h=false ∧ after g (norm D) (anchor g) x h=true
  pair : before (norm D) (anchor g) x a=true ∧ after g (norm D) (anchor g) x a=true
  lower : 3≤price x (g x) (norm D x)
  raw : 3≤price x (g x) (D x)
  knot : ∀ j, backward x0 (JointLink.Artin.lock x0 y0 j) D x≠1

theorem from_case (b : ∀ v, Built v (g v)) (s : ∀ v, sound v (g v) (D v))
    (t : Floor.Witnessed g D z) :
    let x := Floor.print z
    ∃ h, Second g D x (start x) h := by
  let x := Floor.print z
  obtain ⟨h,top,_⟩ := Thread.max_unique x
  have right := (obligatory (b x) (s x)).mpr top
  have paid := (yes01 D x h).mp right.1
  have pos := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,t.yes⟩
  have ne : h≠origin x := by
    intro e
    have y := (Thread.answer top).1.mpr pos
    rw [e,origin,Shores.repeated_side] at y;contradiction
  have m : start x ∈ TwistWord.surplus x (g x) D := t.wrong
  obtain ⟨u,l⟩ := Finset.mem_filter.mp m
  obtain ⟨_,nz,clean,ref⟩ := Finset.mem_filter.mp u
  have old : selected D x (start x) := ⟨ref,clean.1⟩
  have lt : start x<h := by
    apply lt_of_le_of_ne (top.2 _ clean.1)
    intro e
    exact ((Thread.missing (b x) _).mpr top).2 (e ▸ l)
  have p := (Positive.packed x (start x) h).mpr ⟨clean.1.1,top.1,lt.le⟩
  have tag := (Positive.mandatory p).2.2.2.mpr
    (show start x<pairFst (pack (start x) h) by rw [(Positive.code _ _).1];exact lt)
  have extra : returned D x (start x) := ⟨_,⟨old,p⟩,tag⟩
  have actual := exactly (b x) (s x) top
  have high := (amounts (b x) (s x)).2.2.1.mpr ⟨_,extra⟩
  refine ⟨h,top,lt,⟨nz,clean,?_⟩,⟨ne,Sign.normalized top,(Thread.answer top).2.mpr pos⟩,
    ⟨(first _ _ _).2.1.mp old,(first _ _ _).2.1.mp paid⟩,⟨⟨old,p⟩,tag⟩,right,
    ⟨actual.2.1,actual.2.2.1⟩,
    ⟨(read_before (b x) (s x)).mpr extra,(read_after _ _ _ _).mpr old⟩,
    high,t.cost,fun j => (detect (b x) (s x) j).1.mpr ⟨_,extra⟩⟩
  rw [start,Shape.decoded];exact t.yes

theorem direct (p : Batch.Prints Batch.task f) (c : Batch.Conversion)
    (b : ∀ v, Built v (g v)) (u : Public D) (s : ∀ v, sound v (g v) (D v)) :
    ∃ m, ∀ z t, Batch.Opposite f m z t →
    (∃ h, Second g D (Batch.printed c false z) (start (Batch.printed c false z)) h) ∧
    (∃ h, Second g D (Batch.printed c true t) (start (Batch.printed c true t)) h) := by
  obtain ⟨m,q⟩ := Batch.before_limit p c b u s
  exact ⟨m,fun z t o =>
    ⟨from_case b s (q z t o).2.1,from_case b s (q z t o).2.2⟩⟩

theorem physical (b : ∀ v, Built v (g v)) (s : ∀ v, sound v (g v) (D v))
    {k n : ℕ} {M : TM n} {T S : ℕ → ℕ}
    (m : M.DecidesInTimeSpace (Floor.allow D) T S) (small : Floor.low M T S (Floor.overall k) k) :
    ∃ u v : Inside.Data k, u≠v ∧ ∃ h, Second g D (Floor.data u v) (start (Floor.data u v)) h := by
  obtain ⟨u,v,yes,_⟩ := Floor.whole b s m small
  exact ⟨u,v,(Floor.witness_iff b s _ _).mp yes |>.1,from_case b s yes⟩

end
end KnotRoundTrip.Next.Reverse
