import KeepClock

/-! Compare two genuine original slices on one packet. A merged
KEEP has precisely the joint CNF truth table projected to the low
time digits. The distinction from FORBID is the leading zero. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

open Pick (view inject badClock)
def accept (φ ψ : CNF) := Blend.showBits φ.encode ψ.encode true true
def total (φ ψ : CNF) := (φ++ψ).encode.length
def locus (φ ψ : CNF) (s : Bits) := badClock (total φ ψ) s (accept φ ψ)
theorem three (f : φ.Is3CNF) (g : ψ.Is3CNF) : CNF.Is3CNF (φ++ψ) :=
  fun c k => (List.mem_append.mp k).elim (f c) (g c)

theorem ordinary (f : φ.Is3CNF) (g : ψ.Is3CNF) (r : Bits) :
    rawTest (Pick.page (total φ ψ)) (accept φ ψ) r≠[true] ↔
      ∃ t, Blend.gate (total φ ψ) r t ∧
        CNF.eval (Pick.reading (arity (total φ ψ)) t) (φ++ψ)=true := by
  rw [total,CNF.encode_append,List.length_append]
  exact Blend.simultaneous f g r

theorem exact_node (e : Blend.echo (total φ ψ) 0 b s) (f : φ.Is3CNF) (g : ψ.Is3CNF)
    (a : TotalAssignment) :
    node (total φ ψ) s (accept φ ψ) a ↔
      (∀ i≥arity (total φ ψ), a i=false) ∧ a 0=false ∧
      vertex (φ++ψ) (view false (total φ ψ) a) := by
  have q := reprint e a
  unfold node Pick.failed
  rw [and_iff_right q.1,ordinary f g]
  simp_rw [gates e a]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,⟨rfl,k⟩,v⟩
    exact ⟨k,fun i j => ite_eq_right (not_lt_of_ge j),(Pick.correct _ _).symm.trans v⟩
  rintro ⟨k,_,v⟩
  exact ⟨_,⟨rfl,k⟩,(Pick.correct _ _).trans v⟩

theorem slice (e : Blend.echo (total φ ψ) 0 b s)
    (k : Pick.shell (total φ ψ) r) (f : φ.Is3CNF) (g : ψ.Is3CNF) :
    p∈locus φ ψ s ↔
      p∈badClock (total φ ψ) r (Pick.candidate (φ++ψ).encode) ∧ p 0=0 := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨⟨u,fun a c => ?_⟩,?_⟩
    · obtain ⟨l,z,w⟩ := (exact_node e f g a).mp (h a c)
      exact (Pick.exact_node k (three f g) a).mpr ⟨l,Pick.leading _ z,w⟩
    by_contra v
    have t := (exact_node e f g _).mp (h _ (Flags.corner_of p (fun _ => True)))
    have w : Flags.co p (fun _ => True) 0=true := by simp [Flags.co,v]
    exact Bool.false_ne_true (t.2.1.symm.trans w)
  rintro ⟨⟨u,h⟩,l⟩
  refine ⟨u,fun a c => ?_⟩
  obtain ⟨q,_,w⟩ := (Pick.exact_node k (three f g) a).mp (h a c)
  exact (exact_node e f g a).mpr ⟨q,(c 0).1 l,w⟩

end
end KnotRoundTrip.Next.Shore.Paired
