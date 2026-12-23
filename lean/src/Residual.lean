import PageEndpoint

/-! # Prefix substitution for three-literal rows

A residual has exactly the same syntax as its input. Neither the length of
its prefix nor the width of a witness is part of that syntax.
-/

namespace Residual

/-- Indices start at zero. The polarity is `true` for a positive literal. -/
inductive Lit where
  | var (j : Nat) (positive : Bool)
  | const (value : Bool)
  deriving DecidableEq

structure Row where
  x : Lit
  y : Lit
  z : Lit
  deriving DecidableEq

abbrev Formula := List Row

/-- A missing bit is `false` before applying the polarity. -/
def Lit.eval (l : Lit) (w : List Bool) : Bool :=
  match l with
  | .var j positive => (w[j]?).getD false == positive
  | .const value => value

def Row.eval (r : Row) (w : List Bool) : Bool :=
  r.x.eval w || r.y.eval w || r.z.eval w

def eval (F : Formula) (w : List Bool) : Bool :=
  F.all fun r => r.eval w

/-- Substitute known bits, shifting every remaining index to the suffix. -/
def Lit.residual (l : Lit) (p : List Bool) : Lit :=
  match l with
  | .var j positive =>
      if j < p.length then .const (l.eval p) else .var (j - p.length) positive
  | .const value => .const value

def Row.residual (r : Row) (p : List Bool) : Row :=
  ⟨r.x.residual p, r.y.residual p, r.z.residual p⟩

def residual (F : Formula) (p : List Bool) : Formula :=
  F.map fun r => r.residual p

theorem length_residual (F : Formula) (p : List Bool) :
    (residual F p).length = F.length := by
  simp only [residual, List.length_map]

theorem Lit.eval_residual (l : Lit) (p w : List Bool) :
    (l.residual p).eval w = l.eval (p ++ w) := by
  cases l with
  | const => rfl
  | var j positive =>
      by_cases hj : j < p.length
      · simp only [Lit.residual, ite_eq_left hj, Lit.eval, List.getElem?_append_left hj]
      · simp only [Lit.residual, ite_eq_right hj, Lit.eval,
          List.getElem?_append_right (Nat.le_of_not_lt hj)]

theorem Row.eval_residual (r : Row) (p w : List Bool) :
    (r.residual p).eval w = r.eval (p ++ w) := by
  simp only [Row.residual, Row.eval, Lit.eval_residual]

/-- This holds even when the suffix is too short to supply every bit. -/
theorem eval_residual (F : Formula) (p w : List Bool) :
    eval (residual F p) w = eval F (p ++ w) := by
  simp only [eval, residual, List.all_map, Function.comp_def, Row.eval_residual]

def Lit.Bounded (l : Lit) (M : Nat) : Prop :=
  match l with
  | .var j _ => j < M
  | .const _ => True

def Row.Bounded (r : Row) (M : Nat) : Prop :=
  r.x.Bounded M ∧ r.y.Bounded M ∧ r.z.Bounded M

def Bounded (F : Formula) (M : Nat) : Prop :=
  ∀ r ∈ F, r.Bounded M

theorem Lit.bounded_residual {l : Lit} {M : Nat} (h : l.Bounded M) (p : List Bool) :
    (l.residual p).Bounded (M - p.length) := by
  cases l with
  | const => exact True.intro
  | var j positive =>
      change j < M at h
      by_cases hj : j < p.length
      · simp only [Lit.residual, ite_eq_left hj, Lit.Bounded]
      · simp only [Lit.residual, ite_eq_right hj, Lit.Bounded]
        omega

theorem bounded_residual {F : Formula} {M : Nat} (hF : Bounded F M) (p : List Bool) :
    Bounded (residual F p) (M - p.length) := by
  intro r hr
  unfold residual at hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have h := hF s hs
  exact ⟨Lit.bounded_residual h.1 p, Lit.bounded_residual h.2.1 p,
    Lit.bounded_residual h.2.2 p⟩

theorem Lit.eval_take {l : Lit} {M : Nat} (h : l.Bounded M) (w : List Bool) :
    l.eval (w.take M) = l.eval w := by
  cases l with
  | const => rfl
  | var j positive =>
      change j < M at h
      simp only [Lit.eval, List.getElem?_take_of_lt h]

theorem Row.eval_take {r : Row} {M : Nat} (h : r.Bounded M) (w : List Bool) :
    r.eval (w.take M) = r.eval w := by
  unfold Row.eval
  rw [Lit.eval_take h.1, Lit.eval_take h.2.1, Lit.eval_take h.2.2]

/-- Truncating any assignment at the index bound preserves the answer. -/
theorem eval_take {F : Formula} {M : Nat} (hF : Bounded F M) (w : List Bool) :
    eval F (w.take M) = eval F w := by
  apply Bool.eq_iff_iff.mpr
  simp only [eval, List.all_eq_true]
  constructor
  · intro h r hr
    rw [← Row.eval_take (hF r hr) w]
    exact h r hr
  · intro h r hr
    rw [Row.eval_take (hF r hr) w]
    exact h r hr

/-- A satisfying assignment of exactly `M` bits starts with `p`. -/
def Extends (F : Formula) (M : Nat) (p : List Bool) : Prop :=
  ∃ t : List Bool, (p ++ t).length = M ∧ eval F (p ++ t) = true

/-- Keep the same witness width on both sides, even for a whole block `q`
    of prescribed bits after `p`. -/
theorem extends_residual_append_iff {F : Formula} {M : Nat} {p q : List Bool}
    (hF : Bounded F M) (hpq : (p ++ q).length ≤ M) :
    Extends F M (p ++ q) ↔ Extends (residual F p) M q := by
  constructor
  · rintro ⟨t, hlen, hsat⟩
    -- Replace the removed prefix by equally many ignored bits at the end.
    refine ⟨t ++ List.replicate p.length false, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate] at hlen ⊢
      omega
    · rw [eval_residual, ← List.append_assoc, ← List.append_assoc,
        ← eval_take hF, ← hlen, List.take_append_length]
      exact hsat
  · rintro ⟨t, hlen, hsat⟩
    -- Reattach the prefix and truncate, without cutting into `p ++ q`.
    rw [eval_residual, ← List.append_assoc] at hsat
    have cut : ((p ++ q) ++ t).take M = (p ++ q) ++ t.take (M - (p ++ q).length) := by
      rw [List.take_append, List.take_of_length_le hpq]
    refine ⟨t.take (M - (p ++ q).length), ?_, ?_⟩
    · rw [← cut, List.length_take]
      simp only [List.length_append] at hlen ⊢
      omega
    · rw [← cut, eval_take hF]
      exact hsat

theorem extends_residual_iff {F : Formula} {M : Nat} {p : List Bool}
    (hF : Bounded F M) (hp : p.length < M) (b : Bool) :
    Extends F M (p ++ [b]) ↔ Extends (residual F p) M [b] := by
  apply extends_residual_append_iff hF
  simp only [List.length_append, List.length_singleton]
  omega

/-- One row expressing `not x₀ or not xⱼ`. -/
def sample (j : Nat) : Formula :=
  [⟨.var 0 false, .var j false, .const false⟩]

/-- Even for a fixed input, distinct prefix lengths can give the same live
    residual. Here both next bits are possible at both prefixes. -/
theorem live_collision :
    Bounded (sample 0) 3 ∧
    [false].length < [false, true].length ∧ [false, true].length < 3 ∧
    residual (sample 0) [false] = residual (sample 0) [false, true] ∧
    ∀ b : Bool, Extends (sample 0) 3 ([false] ++ [b]) ∧
      Extends (sample 0) 3 ([false, true] ++ [b]) ∧
      Extends (residual (sample 0) [false]) 3 [b] := by
  refine ⟨?_, by decide, by decide, rfl, ?_⟩
  · simp [Bounded, sample, Row.Bounded, Lit.Bounded]
  · intro b
    exact ⟨⟨[false], rfl, rfl⟩, ⟨[], rfl, rfl⟩, ⟨[false, false], rfl, rfl⟩⟩

/-- With different inputs the shared residual can still test a variable:
    it accepts a first bit of `false` and rejects every `true` start. -/
theorem live_shifted_collision :
    Bounded (sample 1) 3 ∧ Bounded (sample 2) 3 ∧
    [true].length < [true, false].length ∧ [true, false].length < 3 ∧
    residual (sample 1) [true] = residual (sample 2) [true, false] ∧
    Extends (sample 1) 3 ([true] ++ [false]) ∧
    Extends (sample 2) 3 ([true, false] ++ [false]) ∧
    Extends (residual (sample 1) [true]) 3 [false] ∧
    ∀ t : List Bool, eval (residual (sample 1) [true]) (true :: t) = false := by
  refine ⟨?_, ?_, by decide, by decide, rfl, ⟨[false], rfl, rfl⟩,
    ⟨[], rfl, rfl⟩, ⟨[false, false], rfl, rfl⟩, fun _ => rfl⟩
  all_goals simp [Bounded, sample, Row.Bounded, Lit.Bounded]

end Residual
