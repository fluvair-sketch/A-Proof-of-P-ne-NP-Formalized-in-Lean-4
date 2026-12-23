import IThreshold
import IClock

/-! The native prefix language, the mobile observations, both Jones
tests and the input head's information transfers on a single panel.
The conclusion about the gate is explicitly a time-space alternative. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT PNP.PrefixLanguage BarrierRoundTrip
open LivePairs LiveFork EqualReturn
open Thread (Built Public)
open Register (Gate)
open Plain (sound)
open Inside (Data cuts)
open Ports (Bits tile)
open scoped Classical
noncomputable section
attribute [local irreducible] print
variable {k n : ℕ} {M : TM n} {S T : ℕ → ℕ} {g : Bits → Bits} {D : Gate}

theorem conflict (u v : Data k) :
    Switch.collision (pair (Inside.source u v)) ↔ u≠v :=
  (involved (Inside.blank u v)).trans (Inside.switch u v)

theorem concrete (u v : Data k) :
    tested (tile true) u v∈PNP.PrefixLanguage.language ↔ u≠v :=
  (live_test (Inside.blank u v)).trans (conflict u v)

theorem prefix_price (h : M.DecidesInTimeSpace PNP.PrefixLanguage.language T S) (k : ℕ) :
    64*k^7≤Multiple.exponent M (S (inquiry k))*T (inquiry k) :=
  time_border h (fun u v => inquiry_length u v true)
    (fun u => mt (concrete u u).mp (fun ne => ne rfl))
    (fun u v => (concrete u v).mpr)

theorem prefix_large (h : M.DecidesInTimeSpace PNP.PrefixLanguage.language T S) (m : ℕ) :
    ∃ N>m, (64:ℕ)^4*N^7≤14300^7*(Multiple.constant M*((S N+1)*T N))^4 := by
  let k := m+1
  obtain ⟨a,b,c⟩ := bounds k (Nat.succ_pos _)
  have d : k≤k^4 := Nat.le_self_pow (by decide) _
  exact ⟨inquiry k,by unfold cuts at a;unfold k at *;omega,as_power M T S (b.trans c) (prefix_price h k)⟩

def allow (D : Gate) : Language := {z | D (pairFst z) (pairSnd z)=false}

theorem fast (p : Public D) : allow D∈P := by
  apply FPPred.mem_P
  exact (FPPred.not p).of_iff (fun w => by simp [allow])

theorem on_tape (D : Gate) (u v : Data k) :
    tested (address k) u v∉allow D ↔ refused D (Inside.source u v) := by
  rw [query]
  simp [allow,refused,data]

theorem diagonal (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y)) (u : Data k) :
    tested (address k) u u∉allow D :=
  (on_tape _ _ _).mpr (required b s (Inside.blank _ _) (mt (conflict u u).mp (fun ne => ne rfl)))

theorem witness_iff (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y)) (u v : Data k) :
    Witnessed g D (Inside.source u v) ↔ u≠v ∧ tested (address k) u v∉allow D := by
  rw [priced b s (Inside.blank u v),conflict,on_tape]

theorem cost_or_signal (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : M.DecidesInTimeSpace (allow D) T S) (k : ℕ) :
    (∃ u v : Data k, Witnessed g D (Inside.source u v)) ∨
    64*k^7≤Multiple.exponent M (S (overall k))*T (overall k) := by
  by_cases c : low M T S (overall k) k
  · obtain ⟨u,v,ne,r⟩ := some_error h full (diagonal b s) c
    exact .inl ⟨u,v,(witness_iff b s u v).mpr ⟨ne,r⟩⟩
  exact .inr (le_of_not_gt c)

theorem whole (b : ∀ y, Built y (g y)) (s : ∀ y, sound y (g y) (D y))
    (h : M.DecidesInTimeSpace (allow D) T S) (c : low M T S (overall k) k) :
    ∃ u v : Data k,
    let x := Inside.source u v
    Witnessed g D x ∧
    (∀ level, exposed level (ask x false)=exposed level (ask x true) ↔ level≤2) ∧
    (∀ m, HiddenPhase.dynamic (pair x) m) ∧
    (∀ r, 0<r → ¬ RingBridge.commonRing (pair x) r) ∧
    ∀ i, ∃ w, ∀ A n, Switch.Both (ask x i) i w (Switch.play A) n := by
  obtain ⟨u,v,ok⟩ := (cost_or_signal b s h k).resolve_right (not_le_of_gt c)
  refine ⟨u,v,ok,fun l => (threshold (Inside.blank u v) l).2,fun m =>
    (HiddenPhase.mixed_iff _ _).mpr ((Switch.reduction _).mp ok.play),ok.play.2.2,?_⟩
  intro i
  obtain ⟨w,hw⟩ := ((ok.forced i).2 i).mpr rfl
  exact ⟨w,fun A n => Switch.using_one hw (Switch.play A) n⟩

end
end KnotRoundTrip.Next.Floor
