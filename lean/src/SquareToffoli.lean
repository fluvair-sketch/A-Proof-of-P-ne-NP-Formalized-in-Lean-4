import SquareHeader

/-! The exact recoding is the reversible Toffoli gate on the first
three bits, also on arbitrary length words. Legal short words use
the official zero extension. This does not assume a physical crossing. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}

def swap (a : TotalAssignment) : TotalAssignment :=
  if a 1 then Spot.toggle true a else a
def turn (w : W) := if Assignment.get w 1 then Spot.turn true w else w
theorem label (a : TotalAssignment) : swap a 0 = (a 0 ^^ (a 1 && a 2)) := by
  cases e : a 1 <;> simp [swap,Spot.toggle,Spot.idx,e]
theorem same_bit (h : i≠0) (a : TotalAssignment) : swap a i=a i := by
  unfold swap;split
  · exact ite_eq_right h
  rfl
theorem twice : Function.Involutive swap := by
  intro x;funext i
  by_cases h : i=0
  · subst i;rw [label,label,same_bit (by decide : 1≠0),same_bit (by decide : 2≠0)]
    simp
  rw [same_bit h,same_bit h]
theorem same_tail (z : W) (a : TotalAssignment) :
    CNF.evalTotal (swap a) (Spot.rest z)=true ↔ CNF.evalTotal a (Spot.rest z)=true :=
  Spot.Ordered.tail (fun _ t => same_bit (by omega) _) _
theorem perm_rule (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal (swap a) (form (!d) z)=true ↔ CNF.evalTotal a (form d z)=true := by
  rw [logic,logic,same_tail,label,same_bit (by decide : 1≠0),same_bit (by decide : 2≠0)]
  apply and_congr_left
  intro _
  unfold rule;cases a 0 <;> cases a 1 <;> cases a 2 <;> cases d <;> decide
theorem recode (d : Bool) (z : W) (a : TotalAssignment) :
    vertex (form (!d) z) (swap a) ↔ vertex (form d z) a := by
  rw [vertex,vertex,width_eq,width_eq,perm_rule]
  apply and_congr_left
  intro _
  exact forall_congr' fun i => forall_congr' fun k =>
    by rw [same_bit (show i≠0 by have := large z;omega)]

theorem read_word (w : W) : Assignment.get (turn w)=swap (Assignment.get w) := by
  unfold turn swap;split
  · exact Spot.agree _ _
  rfl
theorem reversible (w : W) : turn (turn w)=w ∧ (turn w).length=w.length := by
  have e : Assignment.get (turn w) 1=Assignment.get w 1 := by rw [read_word,same_bit (by decide)]
  rw [turn,e]
  unfold turn;split
  · exact (Spot.encode_turn _ _).2
  exact ⟨rfl,rfl⟩
theorem turn_fp : turn∈FP :=
  (FPPred.getBit id_mem_FP (UnaryFn.const 1)).ite_mem_FP (Spot.turn_fp true) id_mem_FP

theorem match_all (d : Bool) (z v : W) :
    ThreeSAT.Witness (emit (!d) z) (turn v) ↔ ThreeSAT.Witness (emit d z) v := by
  have e : (form (!d) z).encode.length=(form d z).encode.length :=
    (same _ _).trans (same _ _).symm
  rw [emit,emit,Inside.Channel.truth (typed _ _),Inside.Channel.truth (typed _ _),
    ←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,read_word,perm_rule,(reversible v).2,e]

theorem observed (z v : W) :
    Spot.forget z (turn v)=Spot.forget z v ∧ Spot.k15 (turn v)=Spot.k15 v := by
  rw [turn];split
  · exact ⟨(Spot.same_projection_word _ _ _).1,Spot.transparent _ _⟩
  exact ⟨rfl,rfl⟩

theorem pinned (z : W) (a : TotalAssignment) :
    Spot.project z (swap a)=Spot.project z a := by
  rw [swap];split
  · exact Spot.projected _ _ _
  rfl

theorem truth (d : Bool) (z : W) : emit d z∈ThreeSAT.language ↔ Elevator.Middle.asks z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (typed d z),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨a,p⟩
    have h := ((actual _ _ _).mp (Chambers.full p)).1
    have k := (original _ _).mpr ⟨put h false false,rfl,rfl⟩
    exact (Spot.flat_onto _ _).mp ⟨_,Chambers.Geo.include_vertex k,rfl⟩ |>.2 _
      (Chambers.Geo.round _) |>.2 |> fun f => (NameSwap.yes _).mpr ⟨_,f⟩
  intro h
  have p := (ThreeSAT.mem_language_iff_witness _).mp ((Spot.decision _).mpr h)
  obtain ⟨v,k⟩ := p
  have a := (Inside.Channel.truth (Spot.typed _) _).mp k
  have r := ((original _ _).mp (Chambers.full (φ:=Spot.plain z) (a:=Assignment.get v) a.2)).1
  have b := lower r
  exact ⟨_,(logic _ _ _).mpr ⟨show rule d false false false from ⟨fun _ _ => rfl,
    fun t => (Bool.false_ne_true t).elim⟩,(put b false false).2⟩⟩

theorem end_to_end (q t : W) (d : Bool) :
    Elevator.Middle.rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language := by
  rw [Elevator.Middle.independent_result.2.2.2.2.2 q t,
    Elevator.Middle.rightBoard,Elevator.Middle.answer,truth]
end
end KnotRoundTrip.Next.Square
