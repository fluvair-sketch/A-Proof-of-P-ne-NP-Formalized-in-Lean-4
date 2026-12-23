import ResidueDegree

/-! Add one layer of the recursive oracle definition. Smolensky's
error estimate is independent of witness fan-in. The new bad set
is in the free input cube, not in the nondeterministic history tree. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}
open Smolensky
variable {N L d : ℕ}

variable {E : Samples N} {Y O : BitString N → BooleanOracle}
variable {M ℓ : ℕ}

def next (d M ℓ : ℕ) := 2*ℓ*(M*d)
def good (Y : BitString N → BooleanOracle) :=
  ∀ z : W, fits ∅ 1 (fun x => Y x z)
def family (U : BooleanOracle) (Y : BitString N → BooleanOracle) := fun x => close U (Y x)

theorem permit (q : window O E d L) (m : L≤M) (s : size D x≤L)
    (h : 1≤ℓ) (b : Bool) :
    ∃ T : Samples N, T.card*2^ℓ≤2^N ∧
      fits (E∪T) (next d M ℓ) (fun z => answer (O z) D b x) := by
  let u := fun z => columns (O z) D x
  have f (i : Fin (tests D x).card) : fits E (M*d) (fun z => u z i) :=
    (verifier q s i).weaken (Subset.refl _) (Nat.mul_le_mul_right _ m)
  unfold fits at f
  choose P a r using f
  obtain ⟨G,mul,err⟩ := Smolensky.exists_gate_approx h (op b) u
  refine ⟨_,err,_,mul _ _ a,fun z v => ?_⟩
  have p : z∉E ∧ z∉(univ.filter fun z =>
      G (fun i => bitVal (u z i)) ≠ bitVal ((op b).eval 3 _ (u z))) := by
    simpa only [mem_union,not_or] using v
  have t : G (fun i => bitVal (u z i))=bitVal ((op b).eval 3 _ (u z)) :=
    not_not.mp fun h => p.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have e : (fun i => P i z)=(fun i => bitVal (u z i)) := funext fun i => r i z p.1
  exact (congrArg G e).trans (t.trans (congrArg bitVal (gate (O z) D x b)))

theorem primary (h : good Y) (u : ¬∃ D b x, z=ask D b x) :
    fits ∅ 1 (fun y => family U Y y z) := by
  have e : (fun y => family U Y y z)=fun y => match z with
      | false::v => U v
      | true::false::v => Y y v
      | _ => false := by
    funext y;rw [family,open_at,standard z u]
    rcases z with _|⟨(_|_),_|⟨(_|_),z⟩⟩ <;> rfl
  rw [e]
  rcases z with _|⟨(_|_),_|⟨(_|_),z⟩⟩ <;> first | exact fits.const _ _ _ | exact h _

theorem stage (a : good Y) (q : window (family U Y) E d L)
    (b : 1≤d) (m : L≤M) (p : 1≤M) (l : 1≤ℓ) (t : z.length≤L*L) :
    ∃ T : Samples N, T.card*2^ℓ≤2^N ∧
      fits (E∪T) (next d M ℓ) (fun y => family U Y y z) := by
  by_cases h : ∃ D b x, z=ask D b x
  · obtain ⟨D,b,x,rfl⟩ := h
    have c : size D x≤L := by
      by_contra! e
      have j := Nat.mul_le_mul e.le e.le
      exact ((room D b x).1.not_ge (t.trans j))
    have u : (fun y => family U Y y (ask D b x))=
        (fun y => answer (family U Y y) D b x) := by
      funext y;rw [family,open_at,reply]
    rw [u]
    exact permit q m c l b
  refine ⟨∅,by simp,(primary (U:=U) a h).weaken (empty_subset _) ?_⟩
  exact Nat.mul_pos (Nat.mul_pos (by decide) l) (Nat.mul_pos p b)

end
end KnotRoundTrip.Next.Residue
