import CausalPage

/-! # How much of the final formula can a causal simulation forget?

An arbitrary shared summary may depend on the ENTIRE final history. On
one history the local lookup table can also be chosen after the fact.
Only the production of each key, given that summary, must precede the
current bit. The counting obstruction needs a strict deficit of just
one bit. It is not a memory bound on arbitrary polynomial-time readers.
-/
namespace Sketch
open Book Observation LivePairs LiveFork QuotientWalk
open scoped Classical
noncomputable section

abbrev Trace (n : ℕ) := Fin n → Bool

structure Code (n : ℕ) (A C : Type) where
  save : Trace n → A
  label : Trace n → Fin n → C
  causal : ∀ x y, save x = save y → ∀ i, (∀ j < i, x j = y j) → label x i = label y i

variable {n : ℕ} {A C : Type} (S : Code n A C)

def clash := ∃ x i j, S.label x i = S.label x j ∧ x i ≠ x j

/-- Even if a different table is used for each source, the pair consisting
of the common summary and that individual table must encode the whole trace. -/
theorem encode (no : ¬ clash S) : ∃ table : Trace n → (C → Bool),
    (∀ x i, table x (S.label x i) = x i) ∧
    Function.Injective (fun x => (S.save x,table x)) := by
  let t (x : Trace n) (c : C) := decide (∃ i, S.label x i = c ∧ x i = true)
  have dec (x : Trace n) (i) : t x (S.label x i) = x i := by
    apply Bool.eq_iff_iff.mpr
    unfold t
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j,e,y⟩
      exact (show x i = x j from Classical.byContradiction (fun bad => no ⟨x,i,j,e.symm,bad⟩)).trans y
    · exact fun yes => ⟨i,rfl,yes⟩
  refine ⟨t,dec,?_⟩
  intro x y same
  have summary : S.save x = S.save y := congrArg Prod.fst same
  have tab : t x = t y := congrArg Prod.snd same
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have equal := S.causal x y summary i ih
    calc
      x i = t x (S.label x i) := (dec _ _).symm
      _ = t y (S.label y i) := by rw [tab,equal]
      _ = y i := dec _ _

theorem deficit [Fintype A] [Fintype C]
    (lost : Fintype.card A * 2^Fintype.card C < 2^n) : clash S := by
  by_contra no
  obtain ⟨d,_,inj⟩ := encode S no
  have le := Fintype.card_le_of_injective _ inj
  simp only [Trace,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
  exact (not_le.mpr lost) le

theorem missing_bit {a : ℕ} [Fintype C] (E : Code n (Trace a) C)
    (lost : a + Fintype.card C < n) : clash E := by
  apply deficit
  simp only [Trace,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_add]
  exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) lost

/-- The conclusion is about ONE completed trace, not a disagreement
between labels from two different completed formulas. -/
theorem obstruction [Fintype A] [Fintype C] {Y : Type} (obs : Page → Y)
    (Q : Trace n → Fin n → Query)
    (forced : ∀ x i, Forced (Q x i) (x i))
    (same : ∀ x i j, S.label x i = S.label x j → ∀ u,
      obs (startAt (child (Q x i) false) u) = obs (startAt (child (Q x j) false) u))
    (lost : Fintype.card A * 2^Fintype.card C < 2^n) :
    ∃ x i j, x i ≠ x j ∧ ∃ y w, Walk machine obs y w y ∧ w.length%2=1 ∧
      y = obs (startAt (child (Q x j) false) false) := by
  obtain ⟨x,i,j,h,ne⟩ := deficit S lost
  have eq := same x i j h
  obtain ⟨s,p,u⟩ := Center.paths (child (Q x i) false)
  obtain ⟨t,r,v⟩ := Center.paths (child (Q x j) false)
  have l := u.trans ((forced x i).2 false)
  have g := v.trans ((forced x j).2 false)
  have path := Routes.project p obs
  rw [eq false,eq true] at path
  refine ⟨x,i,j,ne,_,_,join path (reverse (Routes.project r obs)),?_,rfl⟩
  rw [List.length_append,List.length_reverse]
  cases e : x i <;> cases f : x j <;> simp [e,f] at l g ne <;> omega

/-- At equality the constant-table obstruction is real: for any summary
other than the one assigned to 00...0, that summary and a constant-zero
table cannot lie in the range of an exact code. -/
theorem saturated [Fintype A] [Fintype C] [Nontrivial A]
    (enough : Fintype.card A * 2^Fintype.card C ≤ 2^n) : clash S := by
  by_contra no
  obtain ⟨t,ok,inj⟩ := encode S no
  obtain ⟨a,ne⟩ := exists_ne (S.save (fun _ => false))
  let code (x : Trace n) := (S.save x,t x)
  have bad : (a,fun _ : C => false) ∉ Set.range code := by
    rintro ⟨x,h⟩
    have e : S.save x = a := congrArg Prod.fst h
    have tab : t x = (fun _ => false) := congrArg Prod.snd h
    have zero : x = (fun _ => false) := by
      funext i
      rw [← ok x i,tab]
    exact ne (e.symm.trans (congrArg S.save zero))
  have small := Fintype.card_lt_of_injective_of_notMem (f:=code) inj bad
  simp only [Trace,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at small
  exact (not_lt.mpr enough) small
end
end Sketch
