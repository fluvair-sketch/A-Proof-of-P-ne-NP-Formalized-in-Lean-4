import OwnLineageDeep

/-! A single ordered-pair chain with two version histories. Its
decoding and effective writes are stated on actual checker rows,
without claiming that the rows form a physical execution. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest Backward
open scoped Classical
noncomputable section

variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h : ℕ}

structure Record (C : Chain P S t h a n) : Prop where
  time : t≤P.d
  inside : ∀ i≤min t h, (C.node i).key (t-i) a∈S
  writes : ∀ j, C.Latest j false (C.report.writes j)
  changes : ∀ j, C.Latest j true (C.report.changes j)
  initial : P.d<2^P.w → t<h → Seed P a (C.node t)

theorem trace (width : P.D.w<P.w) (base : closed P (view P S))
    (time : t≤P.d) {m : Meta P.D.toTM.Q} {v : Ink} (fit : NativeFits P.w t m a)
    (s : query P.D P.w t m a v∈layer P S h) :
    ∃ C : Chain P S t h a ⟨m,v⟩, Record C := by
  obtain ⟨C⟩ := chain (n:=⟨m,v⟩) width fit s
  exact ⟨C,time,C.accepted base,C.report.write,C.report.change,C.init width⟩

variable {j : ℕ} (A : TM j) (x : Qualified A)

abbrev Root (t h : ℕ) (S : Set Bits) :=
  Chain (packet A x) S t h (high (verdictAddr j)) ⟨Park.header A,ink⟩

def Ticket (t h : ℕ) (S : Set Bits) : Prop :=
  h≤t ∧ ¬ActualTraceInv (machine A).toTM (packet A x).cfg t
    (Park.header A) (high (verdictAddr j)) ink ∧
  ∃ C : Root A x t h S, Record C

theorem ticket (wide : Time.ready j A≤length A x) (time : t<(packet A x).d)
    (base : closed (packet A x) (view (packet A x) S))
    (s : Time.word A (length A x) t∈layer (packet A x) S h) :
    Ticket A x t h S := by
  have neg := (Own.legal A x).2
  have fit := Time.fits A x wide t time
  have bad := Truth.absent A x t
  have small := shallow (P:=packet A x) (n:=⟨Park.header A,ink⟩) (S:=S) (h:=h)
    neg.stateFits neg.space fit s bad
  exact ⟨small,bad,trace neg.stateFits base time.le fit s⟩

theorem locked {A : TM j} {x : Qualified A} {B : ℕ} {C G : RawCircuit}
    {R : ℕ → Bits → Prop} (wide : Time.ready j A≤length A x)
    (held : Lock A x t B) (base : candidate (packet A x) C)
    (loc : follows (packet A x) (allowed C) R) (root : R h (Time.word A (length A x) t))
    (wf : G.WellFormed (width (packet A x).w))
    (impl : ∀ z : Bits, z.length=width (packet A x).w →
      (z∈allowed G ↔ z∈trim (packet A x) (allowed C) R h)) :
    Ticket A x t h (allowed C) ∨ B<penalty (length A x) G.encode.length := by
  rcases support_or_price held base loc root wf impl with s|bill
  · exact .inl (ticket A x wide held.time.2 (by rw [encoded];exact base.2) s)
  exact .inr bill

theorem late (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
    ∀ (h : ℕ) (C G : RawCircuit) (R : ℕ → Bits → Prop),
    candidate (packet A x) C →
    follows (packet A x) (allowed C) R →
    (∀ t, Time.late A x t → Time.word A (length A x) t∈allowed C →
      R h (Time.word A (length A x) t)) →
    G.WellFormed (width (packet A x).w) →
    (∀ z : Bits, z.length=width (packet A x).w →
      (z∈allowed G ↔ z∈trim (packet A x) (allowed C) R h)) →
    (∃ t, Time.late A x t ∧ Ticket A x t h (allowed C)) ∨
      Size.width (length A x)<32*tally G := by
  obtain ⟨L,get⟩ := late_support A norm
  refine ⟨max L (Time.ready j A),fun x l h C G R cand loc cover wf impl => ?_⟩
  obtain ⟨small,big⟩ := max_le_iff.mp l
  rcases get x small h C G R cand loc cover wf impl with ⟨t,timing,_,_,s⟩|bill
  · exact .inl ⟨t,timing,ticket A x big timing.2 (by rw [encoded];exact cand.2) s⟩
  exact .inr bill

end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.trace
#print axioms CoastlineQ.Own.Lineage.ticket
#print axioms CoastlineQ.Own.Lineage.locked
#print axioms CoastlineQ.Own.Lineage.late
