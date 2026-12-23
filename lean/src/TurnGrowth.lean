import TurnColour
import SparseGaps
import OracleTicket

/-! A uniform polynomial is eventually beaten by the ordinary
exponential. Use the existing square-length reserve at floor(√n),
including the lengths between squares. -/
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

theorem poly (r : Polynomial ℕ) :
    ∃ B, ∀ n≥B, r.eval n<2^n := by
  have p := (UnaryFn.length id_mem_FP).add (UnaryFn.const 1)
  have a := (Wide.eval (p.mul p) r).add (UnaryFn.const 1)
  obtain ⟨k,s⟩ := VerifierLift.Anchor.reserve a
  refine ⟨k*k,fun n h => ?_⟩
  let t := Nat.sqrt n
  have v : k≤t := Nat.le_sqrt.mpr h
  have e : n < (t+1)*(t+1) := Nat.lt_succ_sqrt n
  have f : t*t≤n := Nat.sqrt_le n
  have u := s (List.replicate t false) (by rwa [List.length_replicate])
  simp only [List.length_replicate,VerifierLift.Anchor.count,id_eq] at u
  exact (OracleControl.mono r e.le).trans_lt ((show r.eval ((t+1)*(t+1))<2^(t*t) from u).trans_le
    (Nat.pow_le_pow_right (by decide) f))

theorem short {f : W → W} (u : f∈FP) :
    ∃ B, ∀ x : W, B≤x.length → (f x).length<2^x.length := by
  obtain ⟨r,b⟩ := Cobham.output_length_poly_of_mem_FP u
  obtain ⟨k,p⟩ := poly r
  exact ⟨k,fun x l => (b x).trans_lt (p _ l)⟩

open Positive.Lap (losses solved miss in_losses missed)
def unpaid (f : W → W) (x a : W) := decide (miss f x a)
def balance (f : W → W) (x : W) := ways (span x) (unpaid f x)
def realizes (f xout : W → W) := ∀ x : W, B2.links (B2.exp (xout x)) (balance f x)

theorem local_fp {f : W → W} (v : f∈FP) : Thread.Public (unpaid f) := by
  have u := mem_FP_comp pairFst_mem_FP Positive.Lap.probe_fp
  have a := Positive.valid_fp pairFst_mem_FP u (mem_FP_comp (mem_FP_pair pairFst_mem_FP u) v)
  exact ((Positive.witness_fp pairFst_mem_FP u pairSnd_mem_FP).and a.not).of_iff
    (fun _ => by rw [unpaid,decide_eq_true_eq];rfl)

theorem unpaid_count (f : W → W) (x : W) : balance f x=(losses f x).card := by
  have e : (widthSet (span x)).filter (fun a => unpaid f x a=true)=losses f x := by
    ext a
    rw [mem_filter,Expo.mem,unpaid,decide_eq_true_eq,in_losses]
    exact and_iff_right_of_imp fun q => q.1.2.1.1
  rw [balance,ways,e]

theorem dichotomy (f : W → W) (x : W) :
    (balance f x=0 ↔ x∉missed f) ∧
    (2^(x.length+3)≤balance f x ↔ x∈missed f) := by
  have h : 0<balance f x ↔ x∈missed f := by rw [unpaid_count,Positive.Lap.has_loss]
  refine ⟨by rw [←h];omega,⟨fun t => h.mp (lt_of_lt_of_le (by positivity) t),?_⟩⟩
  intro s
  obtain ⟨t,q⟩ := (Positive.Lap.missed_iff _ _).mp s
  have w : x∉solved Positive.self :=
    mt (Positive.self_test _ _).mp (Positive.Lap.outside _)
  have l := (Tickets.magnitude x).mpr t
  rw [unpaid_count,SlotSpace.active_count,ite_eq_right q]
  rwa [Tickets.rank,SlotSpace.active_count,ite_eq_right w] at l

end
end KnotRoundTrip.Next.Turns
