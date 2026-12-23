import FWJoint

/-! Only the part of a proposed deletion reachable from this one locked
word is charged. The witness found at this frontier is an actual positive
KEEP rule with all its antecedents outside the WHOLE proposed deletion. -/
namespace CoastlineQ.Own.WeaveCut
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced allowed view)
open _root_.CoastlineQ.Own.Origin (stable H back out oldAddr Port remove)
open scoped Classical
noncomputable section

variable {P : Packet} {A : Set Bits} {D : Finset Bits} {u z : Bits}

def arc (P : Packet) (A : Set Bits) (D : Finset Bits) (y w : Bits) :=
  Origin.link P A y w ∧ w∈D

def cone (P : Packet) (A : Set Bits) (D : Finset Bits) (u : Bits) :=
  D.filter (Relation.ReflTransGen (arc P A D) u)

theorem no_later (p : Origin.bounded P) (e : z∈cone P A D u) :
    Origin.degree P z ≤ Origin.degree P u := by
  have path := (Finset.mem_filter.mp e).2
  clear e
  induction path with
  | refl => exact le_rfl
  | tail _ b ih =>
    have k := Origin.one_earlier p b.1
    omega

/-- A header and a single physical failing row. The pool of source
alternatives is selected AFTER the row, not the other way around. -/
def frontier (P : Packet) (A : Set Bits) (D : Finset Bits) (u : Bits) :=
  ∃ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
    r ∈ Stop.positive P ∧
    decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) ∧
    Staged.active P t m a v ∧
    out P t m a v ∈ cone P A D u ∧
    prior (view P (remove A D)) t m a v=true ∧
    ∀ Y : Set Old, (∀ w ∈ Y, Consistent (extendAddr m a) w) →
      (∀ w ∈ Y, out P t m a w ∉ D) →
      hole P (remove A D) t m a v Y ∨ tripleBreak Y

theorem restrict_cut (failed : ¬covers P A (cone P A D u)) :
    frontier P A D u := by
  unfold covers at failed
  push Not at failed
  obtain ⟨r,t,m,a,v,ok,dec,act,old,del,none⟩ := failed
  have free : ¬hit P D t m a v := by
    rintro ⟨O,p,f,mem⟩
    have e : Origin.link P A (out P t m a v) (back P t m a v (keepSelector O p)) :=
      ⟨r,t,m,a,v,_,ok,dec,act,old,f,rfl,rfl⟩
    have reach := (Finset.mem_filter.mp del).2
    exact none ⟨O,p,f,Finset.mem_filter.mpr ⟨mem,reach.tail ⟨e,mem⟩⟩⟩
  have good := (prior_iff old).mpr free
  refine ⟨r,t,m,a,v,ok,dec,act,del,good,?_⟩
  intro Y agree outside
  by_cases h : hole P (remove A D) t m a v Y
  · exact Or.inl h
  · exact Or.inr (fork (lift_pairs act good agree h)
      (fun y => outside v y (Finset.mem_filter.mp del).1))

/-- Exact alternative, with the *original* price of a common compiled
circuit, not a sum of independently discounted witnesses. -/
theorem price_or_frontier {j : ℕ} {M : TM j} {x : Qualified M} {t B : ℕ}
    {C : RawCircuit} (lock : Lock M x t B)
    (start : candidate (packet M x) C)
    (target : Origin.fake M x t ∈ D)
    (init : anchor (packet M x) D)
    (len : ∀ z ∈ D, z.length=width (packet M x).w) :
    let P := packet M x
    let u := Origin.fake M x t
    let A := allowed C
    B < penalty (length M x) (Origin.deletionCost P C (cone P A D u).card) ∨
      frontier P A D u := by
  intro P u A
  by_cases h : covers P A (cone P A D u)
  · have small : cone P A D u ⊆ D := Finset.filter_subset _ _
    have inside : u ∈ cone P A D u := Finset.mem_filter.mpr ⟨target,.refl⟩
    have safe : anchor P (cone P A D u) := by
      intro r a ok dec diff mem
      exact init r a ok dec diff (small mem)
    exact Or.inl (blocked lock start (fun z p => len z (small p)) inside safe h)
  · exact Or.inr (restrict_cut h)

/-- Directly on the original late-ticket criterion, without assuming a
Lock or P=NP. Every list of well-sized circuits preserving INIT either
accepts the same late fake or has an explicit obstruction at a KEEP row.
For a circuit excluded by this dichotomy, the bad row need not sit at
the time of the fake. -/
theorem late_cross {j : ℕ} (M : TM j) (norm : Reset.marked M) :
    ∃ N, ∀ x : Qualified M, N ≤ length M x →
      ∀ (ι : Type) (s : Finset ι) (C : ι → RawCircuit),
      (∀ i∈s, (C i).WellFormed (width (packet M x).w)) →
      (∀ i∈s, initialOK (packet M x) (allowed (C i))) →
      32*(∑ i∈s, tally (C i)) ≤ Size.width (length M x) →
      ∃ t, Time.late M x t ∧
        (¬ActualTraceInv (machine M).toTM (packet M x).cfg t
          (Park.header M) (high (verdictAddr j)) ink) ∧
        ∀ i∈s, Origin.fake M x t ∈ allowed (C i) ∨
          obstacle (packet M x) (allowed (C i)) := by
  obtain ⟨N,pass⟩ := Time.together_late M norm
  refine ⟨N,?_⟩
  intro x big ι s C wf init fee
  let F := s.filter (fun i => stable (packet M x) (allowed (C i)))
  have sm : Time.small M x F C := by
    constructor
    · intro i g
      obtain ⟨inS,st⟩ := Finset.mem_filter.mp g
      exact ⟨wf i inS,by rw [←Backward.encoded];exact (Origin.reference _ _).mp st⟩
    · exact (Nat.mul_le_mul_left 32 (Finset.sum_le_sum_of_subset
        (show F ⊆ s from Finset.filter_subset _ _))).trans fee
  obtain ⟨t,late,falseAt,all⟩ := pass x big ι F C sm
  refine ⟨t,late,falseAt,?_⟩
  intro i mem
  by_cases ok : stable (packet M x) (allowed (C i))
  · exact Or.inl (all i (Finset.mem_filter.mpr ⟨mem,ok⟩))
  · exact Or.inr ((detect (init i mem)).mp ok)

end
end CoastlineQ.Own.WeaveCut
#print axioms CoastlineQ.Own.WeaveCut.no_later
#print axioms CoastlineQ.Own.WeaveCut.restrict_cut
#print axioms CoastlineQ.Own.WeaveCut.price_or_frontier
#print axioms CoastlineQ.Own.WeaveCut.late_cross
