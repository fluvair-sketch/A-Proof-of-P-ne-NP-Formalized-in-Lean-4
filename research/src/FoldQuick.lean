import FoldRows
import FoldEssential

/-! On this unbounded cut family the verified improvement test is
complete. Its first discriminating bit is also precisely the
semantic switch for the winding obstruction and the maximum. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

namespace Row
variable {m : ℕ}

def good (φ : CNF) := ∀ c∈φ, ∃ a b r : Lit, c=[a,b,r] ∧ r.sign=true
theorem ready (m : ℕ) : good (formula m true) := by
  intro c p
  rcases List.mem_append.mp p with k|k
  · rw [(List.mem_replicate.mp k).2]
    exact ⟨_,_,_,rfl,rfl⟩
  rw [List.mem_singleton.mp k];exact ⟨_,_,_,rfl,rfl⟩

theorem load (φ : CNF) (h : good φ) (j : ℕ) :
    CNF.evalTotal (fun _ => true) (CNF.to3Aux j (Expand.family φ)).1=true := by
  induction φ generalizing j with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨a,b,r,rfl,q⟩ := h c List.mem_cons_self
    apply (Expand.split _ _ _ _ _ _).mpr
    exact ⟨.inr (.inr rfl),.inr (.inr rfl),.inr (.inl (by simp [Lit.evalTotal,Lit.mapVar,q])),
      ih (fun _ g => h _ (List.mem_cons_of_mem _ g)) _⟩

theorem decode (m : ℕ) (d : Bool) : Expand.challenge (panel m d)=formula m d := by
  rw [layer,Overall.fixed,Expand.challenge,(Overall.actual _ _).1]
  exact CNF.encode_injective ((Elevator.Screen.encode _).symm.trans (Twin.direct rfl (shape _ _)))

theorem complete (m : ℕ) (d : Bool) : improves (panel m d) ↔ d=true := by
  refine ⟨fun p => (trigger_iff _ _).mp (genuine p),?_⟩
  rintro rfl
  let z := panel m true
  have h : valid true z (fun _ => true) := by
    refine ⟨by simp [Square.rule],fun _ => rfl,.inl rfl,?_⟩
    rw [show Expand.challenge z=formula m true from decode _ _]
    exact load _ (ready _) _
  have u := Chambers.full (Expand.combine (highest (stable m true)) h (fun _ _ _ _ => rfl))
  rw [improves,emit,Inside.Channel.truth (Expand.shape _ _),trial_length,
    ←CNF.evalTotal_get_internal]
  refine ⟨(aligned _ _).ge,?_⟩
  change CNF.evalTotal (Assignment.get (Assignment.ofFn (L z) (trialAt z))) (form true z)=true
  rw [←aligned true z,Filling.writes]
  exact u.2

theorem exact_peak (m : ℕ) (d : Bool) :
    Thread.best (emit true (panel m d)) (choose (panel m d)) :=
  (right _).mpr ((trigger_iff _ _).trans (complete _ _).symm).mp

theorem disputed (m : ℕ) (d : Bool) :
    let z := panel m d
    (z∈solved ↔ d=true) ∧
    ((∃! q, winding z q) ↔ d=true) ∧
    (Thread.best (emit true z) (anchor z) ↔ d=false) ∧
    (choose z≠anchor z ↔ d=true) ∧
    (∀ i, emit i z∈ThreeSAT.language) := by
  have v : (∃! q, winding (panel m d) q) ↔ trigger (panel m d) := single _
  refine ⟨complete _ _,v.trans (trigger_iff _ _),?_,(different _).trans (complete _ _),
    fun i => (Expand.truth _ _).mpr (stable _ _)⟩
  rw [cold,trigger_iff];simp
end Row
end
end KnotRoundTrip.Next.Overall.Fold
