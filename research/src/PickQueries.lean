import PickMasks

/-! Two query models on the same family, both adaptive. In one model
every question on the full public word is allowed. In the other a
question can only test acceptance of a specified Q row. -/
namespace KnotRoundTrip.Next.Shore.Pick.Probes
open Complexity
open scoped Classical
noncomputable section
abbrev W := List Bool
abbrev Key (m : ℕ) := Fin m → Bool
variable {m n : ℕ} {α : Type} {v w : Key m} {r s : W}

def success (v : Key m) (r : W) := accepts (List.ofFn v) r
def test (v : Key m) (r : W) := decide (success v r)
theorem disjoint (p : success v r) (q : success w r) : v=w := by
  have a := returned p
  have b := returned q
  rw [List.length_ofFn] at a b
  exact List.ofFn_injective (a.symm.trans b)
theorem release (u : shell m s) (v : Key m) :
    success v (fixedFrame m s (List.ofFn v)) := by
  simpa only [success,List.length_ofFn] using
    prints (List.ofFn v) (by rw [List.length_ofFn];exact u)
theorem injects {F : Key m → W} (p : ∀ v, success v (F v)) : Function.Injective F := by
  intro v w e
  exact disjoint ((show F v=F w from e) ▸ p v : success v (F w)) (p w)

inductive Plan (α : Type) where
  | done (r : W)
  | ask (i : α) (no yes : Plan α)
def cost : Plan α → ℕ
  | .done _ => 0
  | .ask _ a b => max (cost a) (cost b)+1
def run (O : α → Bool) : Plan α → W
  | .done r => r
  | .ask i a b => if O i then run O b else run O a

open Finset
def correct (O : Key m → α → Bool) (T : Plan α) :=
  (univ : Finset (Key m)).filter fun v => success v (run (O v) T)
theorem mem (O : Key m → α → Bool) (T : Plan α) (v : Key m) :
    v∈correct O T ↔ success v (run (O v) T) := by simp [correct]
theorem start (O : Key m → α → Bool) (r : W) : (correct O (.done r)).card≤1 := by
  apply card_le_one.mpr
  intro x u y v
  exact disjoint ((mem _ _ _).mp u : success x r) ((mem _ _ _).mp v : success y r)

theorem fork (O : Key m → α → Bool) (i : α) (a b : Plan α) :
    correct O (.ask i a b)⊆correct O a ∪ correct O b := by
  intro v t
  simp only [mem,mem_union,run] at t ⊢
  split at t
  · exact Or.inr t
  exact Or.inl t
theorem capacity (O : Key m → α → Bool) (T : Plan α) : (correct O T).card≤2^cost T := by
  induction T with
  | done r => exact start O r
  | ask i a b u v =>
    have x := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (cost a) (cost b))
    have y := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (cost a) (cost b))
    rw [cost,Nat.pow_succ]
    exact ((card_le_card (fork O i a b)).trans (card_union_le _ _)).trans (by omega)
theorem sparse (O : Key m → α → Bool)
    (small : ∀ i v w, O v i=true → O w i=true → v=w) (T : Plan α) :
    (correct O T).card≤cost T+1 := by
  induction T with
  | done r => exact start O r
  | ask i a b u _ =>
    let U := (univ : Finset (Key m)).filter fun v => O v i=true
    have t : U.card≤1 := card_le_one.mpr fun v p w q =>
      small i _ _ (mem_filter.mp p).2 (mem_filter.mp q).2
    have e : correct O (.ask i a b)⊆correct O a ∪ U := by
      intro v p
      simp only [mem,run] at p
      apply mem_union.mpr
      split at p
      · next k => exact .inr (mem_filter.mpr ⟨mem_univ _,k⟩)
      exact .inl ((mem _ _ _).mpr p)
    rw [cost]
    exact ((card_le_card e).trans (card_union_le _ _)).trans (by omega)

def solves (O : Key m → α → Bool) (T : Plan α) := ∀ x, success x (run (O x) T)
theorem count {O : Key m → α → Bool} {T : Plan α} (v : solves O T) :
    (correct O T).card=2^m := by
  have e : correct O T=univ := eq_univ_iff_forall.mpr (fun x => (mem _ _ _).mpr (v x))
  simp [e,Key]
theorem binary {O : Key m → α → Bool} {T : Plan α} (h : solves O T) : m≤cost T := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((count h).symm.trans_le (capacity O T))
theorem search (m : ℕ) (T : Plan W) : (correct (test (m:=m)) T).card≤cost T+1 := by
  exact sparse (test (m:=m)) (fun _ _ _ p q => disjoint (of_decide_eq_true p) (of_decide_eq_true q)) T
theorem blind {T : Plan W} (h : solves (test (m:=m)) T) : 2^m≤cost T+1 :=
  (count h).symm.trans_le (search _ _)
end
end KnotRoundTrip.Next.Shore.Pick.Probes
