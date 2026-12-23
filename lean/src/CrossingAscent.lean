import CrossingShortcut
import CrossingPoint

/-! Instance-wise speedup on a strict new cylinder with no change of tape count or polynomial degree. The full program has changed, so its new short run cannot be used as a run of the old compiler checkpoint. This repeats over any finite depth. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

namespace Bypass
open Elevator.Third hiding Bits
def shortOn (M : TM j) : Set Bits :=
  {p | ∃ c, ∀ x : Bits, p <+: x → c≤x.length → M.halted (run M x c)}
def bound (M B : TM j) (c : ℕ) :=
  ∀ (x : Bits) (t : ℕ), M.halted (run M x t) → B.halted (run B x (c+t))
def timed (M : TM j) (a : ℕ) := ∃ T, M.DecidesInTime Shore.Q T ∧ BigO T (·^a)

theorem now {B : TM j} (h : instant B x t) : B.halted (run B x t) := by
  obtain ⟨_,r,k,_⟩ := h
  rw [run,sim B r];exact k

theorem bounded (M : TM j) (r : Rule) (n : ℕ) (l : 0<n) :
    bound M (wrap M n r) (2*n+2) := by
  intro x t g
  let B := wrap M n r
  cases f : flag r x n with
  | true =>
    have u : B.halted (run B x (2*n+2)) := now (skip M n r x l f)
    rw [after _ _ (Nat.le_add_right _ _) u];exact u
  | false =>
    obtain ⟨m,p,s,_⟩ := real M x t
    have h := B.reachesIn_trans (reset M n r x l f) (simulate M n r s)
    have q : B.halted (run B x (2*n+2+m)) := by
      rw [run,sim B h];exact congrArg Sum.inr g
    rw [after _ _ (Nat.add_le_add_left p (2*n+2)) q];exact q

theorem monotone {B : TM j} {c : ℕ} (h : bound M B c) : shortOn M ⊆ shortOn B := by
  rintro p ⟨t,q⟩
  exact ⟨c+t,fun x g l => h _ _ (q _ g (by omega))⟩

theorem outside (h : M.DecidesInTime Shore.Q T) {p : Bits} (s : p∈shortOn M) :
    apart p (header M) := by
  obtain ⟨t,f⟩ := s
  intro e
  have v : ∃ q, p <+: q ∧ header M <+: q :=
    e.elim (fun u => ⟨_,u,List.prefix_refl _⟩) (fun u => ⟨_,List.prefix_refl _,u⟩)
  obtain ⟨q,a,b⟩ := v
  let y := q++List.replicate t true
  have l : t≤y.length := by simp [y]
  have r : q <+: y := List.prefix_append _ _
  exact Nat.not_lt_of_le (l.trans (Nat.le_succ _)) (Crossing.lower (b.trans r) h (f y (a.trans r) l))

theorem self (h : M.DecidesInTime Shore.Q T) : header M∉shortOn M :=
  fun s => outside h s (.inl (List.prefix_refl _))
theorem advance (h : timed M a) :
    ∃ B : TM j, timed B a ∧ (∃ c, bound M B c) ∧ shortOn M ⊂ shortOn B ∧
      header M∈shortOn B ∧ apart (header M) (header B) := by
  obtain ⟨T,d,w⟩ := h
  obtain ⟨L,no⟩ := own d w
  let n := (header M).length+L+1
  have a' : (header M).length<n := by unfold n;omega
  obtain ⟨b,g⟩ := switch d a' (fun x p l => no x p (by unfold n at l;omega))
  let B := wrap M n (monitor (header M))
  have r := bounded M (monitor (header M)) n (by omega)
  have k : header M∈shortOn B :=
    ⟨2*n+2,fun x e u => now (g x e (by omega))⟩
  exact ⟨B,⟨_,b,(BigO.const_le_pow _ _).add w⟩,⟨_,r⟩,⟨monotone r,fun v => self d (v k)⟩,
    k,outside b k⟩

theorem sequence (h : timed M a) :
    ∃ B : ℕ → TM j, B 0=M ∧ (∀ k, timed (B k) a) ∧
      (∀ k, ∃ c, bound (B k) (B (k+1)) c) ∧ StrictMono (fun k => shortOn (B k)) ∧
      ∀ m n : ℕ, m<n → header (B m)∈shortOn (B n) ∧ apart (header (B m)) (header (B n)) := by
  let S := {Y : TM j // timed Y a}
  choose step law using fun b : S => advance b.property
  let f : S → S := fun y => ⟨step y,(law y).1⟩
  let V (k : ℕ) := f^[k] (⟨M,h⟩ : S)
  let B (k : ℕ) : TM j := (V k).val
  have eq (k) : B (k+1)=step (V k) := by
    unfold B V;rw [Function.iterate_succ_apply']
  have sm : StrictMono (fun k => shortOn (B k)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [eq]
    exact (law (V i)).2.2.1
  refine ⟨B,rfl,fun k => (V k).property,fun k => by rw [eq];exact (law _).2.1,
    sm,fun i k t => ?_⟩
  have early : header (B i)∈shortOn (B (i+1)) := by rw [eq];exact (law (V i)).2.2.2.1
  have b : header (B i)∈shortOn (B k) := sm.monotone (show i+1≤k from t) early
  obtain ⟨T,d,_⟩ := (V k).property
  exact ⟨b,outside d b⟩
end Bypass

end
end KnotRoundTrip.Next.Crossing
