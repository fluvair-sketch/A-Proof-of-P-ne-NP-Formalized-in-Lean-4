import TurnRank

/-! An unconditional and all-degrees lower bound, for WRITING a
projected braid representative. It holds even on the measured P
control. That reporting task is strictly more output than the
decision problem on the board. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Coherence.High (strand clear active delta)
open Spot.Ordered.Screen (advance adv_unique angular slide)
open Spot.Free (board)
open Spot.Ordered (sample site)

def source (w : W) (d : Bool) := code d (board w)
def printed (w : W) (d : Bool) (l : Diagram) :=
  slide (clear w) (motion w (source w d)) (strand w false l)
def presents (w : W) (d : Bool) (l : Diagram) :=
  B2.links (B2.exp l) (Tickets.rank (source w d))

theorem big (w : W) (d : Bool) :
    w.length≤(source w d).length ∧ source w d∈SAT3 := by
  have h := ThreeSAT.witness_length_le _ _ (Spot.Ordered.is_witness (w:=w)
     d (i:=w.length+1) (by omega))
  rw [sample,Spot.Ordered.length_single,site] at h
  exact ⟨by unfold source;omega,
    (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,(Spot.Ordered.output _ _).1⟩⟩

theorem raw_bound (d : Bool) (l : Diagram) (t : presents w d l) :
    2^(w.length+4)≤l.length := by
  have e := big w d
  have m := (Tickets.magnitude _).mpr e.2
  have v : 2^(w.length+4)≤2*Tickets.rank (source w d) := by
    rw [pow_succ' 2 (w.length+3)]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (by omega)).trans m)
  apply v.trans
  have b := cost l
  unfold presents B2.links at t
  rw [t,abs_of_nonneg (by positivity)] at b
  exact_mod_cast b

theorem necessary (h : 8≤w.length) (d : Bool) (l : Diagram) (t : printed w d l) :
    presents w d l ∧ 2^(w.length+4)≤l.length := by
  have q : presents w d l := by
    rw [presents,B2.links,←value]
    exact (project h _ t).1
  exact ⟨q,raw_bound d l q⟩

def load (f : W → W) (w : W) := (f (board w)).length+1

theorem arbitrarily {f : W → W} (u : f∈FP) :
    ∀ m : ℕ, ∃ w : W, m≤w.length ∧ 8≤w.length ∧
      (f (board w)).length < 2^(w.length+4) := by
  let X (z : W) := List.replicate (VerifierLift.Anchor.count z) false
  have fp : X∈FP := VerifierLift.Anchor.count_fp.replicate_mem_FP false
  have t : UnaryFn (load f ∘ X) :=
    (UnaryFn.length (mem_FP_comp (mem_FP_comp fp Spot.Free.board_fp) u)).add (UnaryFn.const 1)
  obtain ⟨B,l⟩ := VerifierLift.Anchor.reserve t
  intro m
  let z := List.replicate (B+m+8) false
  have k : z.length=B+m+8 := List.length_replicate
  have sz : (X z).length=VerifierLift.Anchor.count z := List.length_replicate
  have e : z.length≤(X z).length := by
    rw [sz,VerifierLift.Anchor.count]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have c : load f (X z)≤2^(X z).length := by rw [sz];exact l z (by omega)
  exact ⟨X z,by omega,by omega,lt_of_lt_of_le c
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem impossible (f : W → W) (u : f∈FP) (m : ℕ) :
    ∃ w : W, m≤w.length ∧ 8≤w.length ∧ ∀ d,
       ¬presents w d (f (board w)) ∧ ¬printed w d (f (board w)) := by
  obtain ⟨w,l,v,e⟩ := arbitrarily u m
  exact ⟨w,l,v,fun d =>
    ⟨fun q => (Nat.not_le.mpr e) (raw_bound _ _ q),
     fun q => (Nat.not_le.mpr e) (necessary v _ _ q).2⟩⟩

end
end KnotRoundTrip.Next.Turns
