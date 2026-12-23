import VLRawHistory

/-!
Compare an ordinary original Book against the same Book with just
one extra bit of common retention required. The price increase on a
box is exactly 0 or 1. The same two matrices are used in the reference
and constrained optimizations, and have entirely local entries.
-/
namespace VerifierLift.Raw
noncomputable section
open scoped Classical
open PNP Replay Residue Complexity BarrierRoundTrip
open Single (number pass count)
variable {m d L z : ℕ}

def base (m L : ℕ) := Q m L*N m L
def target (m L z : ℕ) := Q m L*(N m L-(number m-z))+1
def allowed (m d L z : ℕ) := Fraction.costs false (run m d L) (Q m L) (number m-z) 1
def actual (m d L : ℕ) := Nat.card (shared (Q m L) (fixed (run m d L)))
def rise (m d L : ℕ) := IsLeast (allowed m d L 0) (base m L+1)
def flat (m d L : ℕ) := IsLeast (allowed m d L 0) (base m L)

theorem legal (m L : ℕ) :
    0<scale m L ∧ 4*(3*scale m L)≤Q m L ∧ E m L+1≤Q m L ∧ 0<Q m L :=
  ⟨(dimensions m L).1,by unfold Q E;omega,(dimensions m L).2.2.2.2.1,by unfold Q;omega⟩

theorem ordinary (m d L : ℕ) :
    Accurate (fixed (run m d L)) (Q m L) ∧
    (fixed (run m d L)).total (Q m L)=base m L ∧
    actual m d L=2^(Q m L*(N m L-count m d L)) ∧
    (∀ u : Book (E m L), Accurate u (Q m L) → base m L≤u.total (Q m L)) := by
  obtain ⟨F,h,_⟩ := extracted m d L
  obtain ⟨a,b,c⟩ := switch F _ h (legal m L).2.2.1
  rw [sized] at a
  exact ⟨c,b,a,fun u g => Window.total u (legal m L).2.2.1 g⟩

theorem reading (z m d L : ℕ) : 2^(target m L z)≤actual m d L ↔ z<pass m d L := by
  obtain ⟨F,h,_⟩ := extracted m d L
  have sz : number m-z≤2^E m L := (Nat.sub_le _ _).trans (dimensions m L).2.2.2.1
  have g := fixed_test F _ h (legal m L).2.2.1 sz
  rw [sized] at g
  have sum := Single.partition m d L
  exact g.trans (by omega)

theorem held (room : z+3≤number m) (d L : ℕ) :
    IsLeast (allowed m d L z)
      (base m L + if pass m d L≤z then Q m L*(z-pass m d L)+1 else 0) := by
  obtain ⟨F,h,a⟩ := extracted m d L
  have sz : number m-z≤2^E m L := (Nat.sub_le _ _).trans (dimensions m L).2.2.2.1
  have pay := exact_cost (s:=1) F _ h a (legal m L).2.2.1 (by omega) sz (legal m L).2.2.2
  have sum := Single.partition m d L
  simp only [amount,sized,
    show number m-z≤count m d L ↔ pass m d L≤z by omega,
    show count m d L-(number m-z)=z-pass m d L by omega] at pay
  exact pay

theorem available (room : z+3≤number m) (d L : ℕ) :
    base m L∈allowed m d L z ↔ z<pass m d L := by
  have best := held room d L
  constructor
  · intro cheap
    have strict := best.2 cheap
    by_contra! no
    rw [ite_eq_left no] at strict
    omega
  · intro p
    rw [ite_eq_right (not_le.mpr p),add_zero] at best
    exact best.1

theorem three (big : 2≤m) : 3≤number m := by
  have a : 2^2≤m^(m^2+5) := (Nat.pow_le_pow_left big 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  unfold number
  omega

theorem jump (big : 2≤m) (d L : ℕ) :
    (rise m d L ↔ pass m d L=0) ∧
    (flat m d L ↔ 0<pass m d L) ∧
    (rise m d L ↔ actual m d L<2^target m L 0) ∧
    (rise m d L ↔ Single.High m d L) := by
  have cost := held (z:=0) (three big) d L
  have h : rise m d L ↔ pass m d L=0 := by
    by_cases p : pass m d L≤0
    · rw [ite_eq_left p,Nat.zero_sub,mul_zero,zero_add] at cost
      exact iff_of_true cost (Nat.eq_zero_of_le_zero p)
    · rw [ite_eq_right p,add_zero] at cost
      exact iff_of_false (fun yes => Nat.succ_ne_self _ (IsLeast.unique yes cost))
        (fun z => p z.le)
  have l : flat m d L ↔ 0<pass m d L := by
    refine ⟨fun v => (available (z:=0) (three big) d L).mp v.1,fun z => ?_⟩
    rw [ite_eq_right (not_le.mpr z),add_zero] at cost
    exact cost
  have t := reading 0 m d L
  rw [h,l,(Single.bands m d L).1,← Single.empty]
  omega

theorem endpoint :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ m≥2, ∃ L, rise m m L) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 2≤m ∧ ∃ L, rise m m L) ∧
    (P=NP ↔ ∃ m≥2, ∀ L, flat m m L) := by
  have a : ArithmeticTransfer.SourceTransfer ↔ ∀ m≥2, ∃ L, rise m m L := by
    constructor
    · intro sep m big
      obtain ⟨L,h⟩ := Single.equivalent.1.mp sep m (by omega) m (by omega)
      exact ⟨L,(jump big _ _).2.2.2.mpr h⟩
    · intro all
      apply Positive.Lap.r1_strength.mpr
      apply Single.equivalent.2.1.mpr
      intro B
      obtain ⟨L,h⟩ := all (B+2) (by omega)
      exact ⟨B+2,by omega,by omega,L,(jump (by omega : 2≤B+2) _ _).2.2.2.mp h⟩
  have b := Positive.Lap.r1_strength.symm.trans a
  refine ⟨a,⟨fun h B => ⟨B+2,by omega,by omega,b.mp h _ (by omega)⟩,?_⟩,?_⟩
  · intro all
    apply Single.equivalent.2.1.mpr
    intro B
    obtain ⟨m,l,g,L,r⟩ := all B
    exact ⟨m,l,by omega,L,(jump g _ _).2.2.2.mp r⟩
  · constructor
    · intro eq
      have notAll := mt b.mpr (not_not.mpr eq)
      push Not at notAll
      obtain ⟨m,g,h⟩ := notAll
      exact ⟨m,g,fun L => (jump g _ _).2.1.mpr
        (Nat.pos_of_ne_zero (mt (jump g _ _).1.mpr (h L)))⟩
    · rintro ⟨m,g,h⟩
      by_contra sep
      obtain ⟨L,v⟩ := b.mp sep m g
      exact Nat.succ_ne_self _ (IsLeast.unique v (h L))

end
end VerifierLift.Raw
