import Backward
import OwnExact

/-! The consequence operator on actual printed questions is time graded. Only the leading time is decoded, so no injectivity is assumed for overflowing successor heads. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

def H (P : Packet) (A : Set Bits) := {z | Forced P A z}
def degree (P : Packet) (z : Bits) := Nat.fromBits (z.take P.w)
def bounded (P : Packet) := P.d < 2^P.w
def stable (P : Packet) (A : Set Bits) := H P A ⊆ A
def minimum (P : Packet) := {z | ∀ S, stable P S → z∈S}

theorem step_layer (P : Packet) (A : Set Bits) (h : ℕ) :
    layer P A (h+1)=H P (layer P A h) := rfl
theorem reference (P : Packet) (A : Set Bits) :
    stable P A ↔ closed P (view P A) := (closure P A).symm
theorem time (P : Packet) (l : t<2^P.w) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
    degree P (query P.D P.w t m a v)=t := by
  simp only [degree,format,typedInvHeader,List.append_assoc]
  rw [List.take_left' (Nat.length_toBits _ _),Nat.fromBits_toBits l]
theorem change_prior {m : Meta P.D.toTM.Q} {a : Addr} {u : Old}
    (old : prior (view P A) t m a u=true)
    (step : ∀ f : Fin 2 → Fin 2 ⊕ Bool, distinctB (fun i => extendAddr m a (f i))=true →
      let z := query P.D P.w t m (fun i => extendAddr m a (f i)) (fun i => u (f i))
      z∈A → z∈B) : prior (view P B) t m a u=true := by
  rw [prior,testAllKeep_iff] at old ⊢
  intro f mem
  have e := old f mem
  dsimp only at e ⊢
  split
  · rename_i d
    rw [ite_eq_left d] at e
    exact (Backward.see _ _ _ _ _ _).mpr (step _ d ((Backward.see _ _ _ _ _ _).mp e))
  rfl

theorem lower_step (p : bounded P) (v : z∈H P A)
    (g : ∀ y∈A, degree P y+1=degree P z → y∈B) : z∈H P B := by
  change Forced P A z at v
  unfold bounded at p
  cases v with
  | seed r a h d u => exact Forced.seed r a h d u
  | step r t m a v h d l u =>
    refine Forced.step r t m a v h d l (change_prior u ?_)
    intro f _ y a'
    apply g y a'
    unfold y
    have k := l.1
    rw [time P (by omega : t<2^P.w),time P (by omega : t+1<2^P.w)]

theorem mono (P : Packet) (g : A⊆B) : H P A ⊆ H P B := by
  intro y t
  change Forced P A y at t
  cases t with
  | seed r a h d u => exact Forced.seed r a h d u
  | step r t m a v h d l u =>
    exact Forced.step r t m a v h d l (change_prior u (fun _ _ e => g e))
theorem degree_le (p : bounded P) (g : z∈H P A) : degree P z≤P.d := by
  change Forced P A z at g
  unfold bounded at p
  cases g with
  | seed r a h d u =>
    rw [time P (Nat.two_pow_pos _)]
    exact Nat.zero_le _
  | step r t m a v h d l u =>
    have k := l.1
    rw [time P (by omega : t+1<2^P.w)]
    exact k

theorem monotone (P : Packet) (g : A⊆B) (h : ℕ) : layer P A h⊆layer P B h := by
  induction h with
  | zero => exact g
  | succ h ih => exact mono P ih
theorem min_closed (P : Packet) : stable P (minimum P) :=
  fun _ b S s => s (mono P (A:=minimum P) (B:=S) (fun _ g => g S s) b)
theorem fixed (P : Packet) : H P (minimum P)=minimum P := by
  refine Set.Subset.antisymm (min_closed _) (fun _ h => h _ ?_)
  exact mono _ (min_closed _)
theorem valid (r : stable P A) (h : ℕ) : stable P (layer P A h) := by
  induction h with
  | zero => exact r
  | succ h ih => exact mono P ih
theorem decreasing (r : stable P A) (h : ℕ) : layer P A (h+1) ⊆ layer P A h := valid r _
theorem contained (r : stable P A) (h : ℕ) : layer P A h⊆A := by
  induction h with
  | zero => exact Set.Subset.rfl
  | succ h ih => exact (decreasing r h).trans ih

theorem grounded (p : bounded P) (g : z∈layer P A h) (l : degree P z<h) :
    z∈minimum P := by
  induction h generalizing z with
  | zero => omega
  | succ h ih =>
    apply min_closed
    refine lower_step p g (fun y t e => ih t ?_)
    omega
theorem precisely (p : bounded P) (s : stable P A) (l : degree P z<h) :
    z∈layer P A h ↔ z∈minimum P :=
  ⟨fun v => grounded p v l,fun v => v _ (valid s h)⟩
theorem stabilizes (p : bounded P) (s : stable P A) (l : P.d<h) :
    layer P A h=minimum P := by
  ext y
  refine ⟨fun v => ?_,fun v => v _ (valid s h)⟩
  apply grounded p v
  cases h with
  | zero => omega
  | succ h => exact (degree_le p (show y∈H P (layer P A h) from v)).trans_lt l

end
end CoastlineQ.Own.Origin
