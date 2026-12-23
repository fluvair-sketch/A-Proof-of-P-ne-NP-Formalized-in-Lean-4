import CrossingRestart
import CrossingContact
import CrossingHistory

/-! A real constant-time answer on the old prefix. This is a transformation of one globally correct decider into a different decider with at most additive constant overhead. Correctness alone forces the new description prefix to be incomparable with the old one. -/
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
def monitor (p : Bits) (i : ℕ) (g : Γ) := decide (g≠Γ.blank ∧ (i≤p.length → g=tape p i))
theorem matches_prefix {d : ℕ} (v : p.length<d) :
    flag (monitor p) x d = true ↔ p <+: x ∧ d≤x.length+1 := by
  rw [observed]
  simp only [monitor,decide_eq_true_eq]
  constructor
  · intro h
    have l : d≤x.length+1 := by
      by_contra! e
      apply (h _ e).1
      rw [tape,Tape.init_cells_succ,List.getElem?_map,List.getElem?_eq_none le_rfl];rfl
    refine ⟨spells (by omega) (fun i g => ((h i (by omega)).2 (by omega)).symm),l⟩
  rintro ⟨⟨u,h⟩,l⟩ i b
  have a : agrees p x (p.length+1) := common (u:=[]) (List.append_nil _).symm h.symm rfl
  exact ⟨Walk.nonblank x (by omega),fun g => (a i (by omega)).symm⟩

def instant (M : TM j) (x : Bits) (b : ℕ) :=
  ∃ f, M.reachesIn b (M.initCfg x) f ∧ M.halted f ∧ f.output.cells 1=Γ.zero

theorem switch (d : M.DecidesInTime Shore.Q T)
    (k : p.length<n) (good : ∀ x : Bits, p <+: x → n ≤ x.length+1 → x∉Shore.Q) :
    let B := wrap M n (monitor p)
    B.DecidesInTime Shore.Q (fun s => 2*n+2+T s) ∧
    ∀ x : Bits, p <+: x → n ≤ x.length+1 → instant B x (2*n+2) :=
  ⟨decides M n (monitor p) (by omega) d (fun x v => good x ((matches_prefix k).mp v).1
    ((matches_prefix k).mp v).2),fun x h l => skip M n (monitor p) x (by omega)
    ((matches_prefix k).mpr ⟨h,l⟩)⟩

def apart (x y : Bits) := ¬(x <+: y ∨ y <+: x)
theorem different (h : M.DecidesInTime Shore.Q T)
    (instantaneous : ∀ x : Bits, p <+: x → n ≤ x.length → instant M x t) :
    apart p (header M) := by
  intro s
  have meet : ∃ q, p <+: q ∧ header M <+: q := s.elim
    (fun e => ⟨_,e,List.prefix_refl _⟩) (fun e => ⟨_,List.prefix_refl _,e⟩)
  obtain ⟨q,a,b⟩ := meet
  let y := q++List.replicate (n+t) false
  have k : q <+: y := List.prefix_append _ _
  have l : y.length=q.length+(n+t) := by simp [y]
  obtain ⟨v,r,halt,_⟩ := instantaneous y (a.trans k) (by omega)
  have stop : M.halted (run M y t) := by rw [run,sim M r];exact halt
  have u := Crossing.lower (b.trans k) h stop
  omega

theorem accelerate (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ (B : TM j) (c : ℕ),
      B.DecidesInTime Shore.Q (fun s => c+T s) ∧
      BigO (fun s => c+T s) (·^a) ∧ apart (header M) (header B) ∧
      ∀ x : Bits, header M <+: x → c≤x.length →
        instant B x c ∧ ∀ t, M.halted (run M x t) → c<t := by
  obtain ⟨L,no⟩ := own d w
  let n := (header M).length+L+1
  have a' : (header M).length<n := by unfold n;omega
  obtain ⟨b,g⟩ := switch d a' (fun x p l => no x p (by unfold n at l;omega))
  let B := wrap M n (monitor (header M))
  let c := 2*n+2
  have early (x : Bits) (p : header M <+: x) (l : c≤x.length) : instant B x c :=
    g x p (by unfold c at l;omega)
  refine ⟨B,c,b,(BigO.const_le_pow c a).add w,different b early,
    fun x p l => ⟨early x p l,fun t r => ?_⟩⟩
  have u := Crossing.lower p d r
  omega
end Bypass

end
end KnotRoundTrip.Next.Crossing
