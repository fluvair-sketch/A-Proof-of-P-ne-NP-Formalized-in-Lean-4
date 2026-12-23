import ForcedWalsh

/-! # Observation becomes a lower bound on replay time

This is the exact finite-rule statement. The machine need not halt on
negative inputs. Converting a particular print format to such a stationary
sign-recognizer, with a polynomial overhead, is a separate coding argument.
-/
namespace ReplayTime
open PNP.TriangleSimulation LivePairs FixedTests
open scoped Classical
noncomputable section
variable {A Q : Type} [DecidableEq Q]
variable {M : Machine A} {L : LocalRule Q}

def seen (M : Machine A) (q : Query) (t : ℕ) :=
  M.readBit (orbit M.next t (M.start (packed q)))

def stopped (M : Machine A) (q : Query) (t : ℕ) :=
  M.next (orbit M.next t (M.start (packed q))) = orbit M.next t (M.start (packed q)) ∧
  seen M q t=true

theorem bounded_read (P : Presentation M L) {k d : ℕ} (hd : 0<d) (fits : L.level d ≤ k)
    {x y : Query} (e : view k x=view k y) :
    seen M x (radius d (packed x)) = seen M y (radius d (packed y)) := by
  have same := ((local_absorption L d hd).mono fits).constant_on_types
    (u:=packed x) (v:=packed y) e
  unfold seen;rw [P.answers,P.answers];exact same

theorem late (P : Presentation M L) {k d : ℕ} (hd : 0<d) (fits : L.level d ≤ k)
    {x y : Query} (e : view k x=view k y) (reject : ∀ s, seen M y s≠true)
    {t : ℕ} (yesX : stopped M x t) : (packed x).length.succ.succ ^ d < t := by
  by_contra! early
  have eq := bounded_read P hd fits e
  apply reject (radius d (packed y));rw [← eq]
  unfold seen
  rw [orbit_stays _ _ t (radius d (packed x)) early yesX.1];exact yesX.2

/-- Any sound positive account gives the same lower bound, without
identifying which private witness its generator may have found. -/
theorem verifier (P : Presentation M L) {k : ℕ} (hd : 0<k) (fits : L.level k ≤ k)
    (safe : ∀ q t, seen M q t=true → yes q) {x y : Query}
    (e : view k x=view k y) (neg : ¬yes y) {t} (ok : stopped M x t) :
    ((packed x).length + 2)^k < t := late P hd fits e (fun n r => neg (safe _ n r)) ok

/-- Even a recognizer of a coefficient sign suffices. No truth oracle. -/
theorem other_sign {s : Finset Query} {w : Query → Int} {k : ℕ}
    (zero : ∀ g : List ℕ → Int, ∑ q ∈ s, w q * g (view k q) = 0)
    {x : Query} (mem : x ∈ s) (pos : 0 < w x) :
    ∃ y ∈ s, view k x = view k y ∧ w y < 0 := by
  by_contra! none
  let g := fun v => if view k x=v then (1:Int) else 0
  have high : 0 < ∑ q ∈ s, w q * g (view k q) := by
    apply Finset.sum_pos'
    · intro q h;by_cases e : view k x=view k q
      · simpa [g,e] using none q h e
      · simp [g,e]
    · exact ⟨x,mem,by simpa [g] using pos⟩
  rw [zero] at high;exact (lt_irrefl _ high)

theorem printer (P : Presentation M L) {k : ℕ} (hd : 0<k) (fits : L.level k ≤ k)
    {s : Finset Query} {w : Query → Int}
    (zero : ∀ g : List ℕ → Int, ∑ q ∈ s, w q * g (view k q) = 0)
    (safe : ∀ q ∈ s, ∀ t, seen M q t=true → 0<w q)
    {x : Query} (mem : x∈s) (pos : 0<w x) {t} (ok : stopped M x t) :
    ((packed x).length+2)^k<t := by
  obtain ⟨y,hy,e,neg⟩ := other_sign zero mem pos
  exact late P hd fits e (fun n r => (not_lt.mpr neg.le) (safe _ hy n r)) ok
end
end ReplayTime
