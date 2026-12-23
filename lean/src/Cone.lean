import PNP.TriangleSimulation
import BinaryLaws

/-!
# Exact reduction of all two-state triangular probes

Represent each successive row as an integer-indexed sequence. Only the finite
window seen by the specified apex is used. No bound on the number of steps
is needed except positivity, padding, and parity of the radius.
-/
namespace Cone
open PNP.TriangleSimulation BinaryLaws
abbrev Line := Int → Fin 2

def next (op : Bin) (x : Line) (i : Int) := op (x i) (x (i+1))

def run (op : Bin) (x : Line) : Nat → Line
  | 0 => x
  | t+1 => next op (run op x t)

theorem run_shift (op : Bin) (x : Line) (t : Nat) :
    run op x (t+1) = run op (next op x) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (next op) ih

private theorem merge_window (op : Bin) (x : Line) (i : Int) (n : Nat) :
    merge op (window (n+1) x i) = window n (next op x) i := by
  funext j
  change op (x (i+j.val)) (x (i+((j.val+1:Nat):Int))) = _
  simp [window,next,Int.add_assoc]

private theorem shrink_eq (op : Bin) (x : Line) (i : Int) (n t : Nat) :
    shrink op n t (window (n+t) x i) = window n (run op x t) i := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    change shrink op n t (merge op (window ((n+t)+1) x i)) = _
    rw [merge_window, ih, run_shift]

theorem apex_eq (op : Bin) (x : Line) (r : Nat) :
    apex op r x = run op x (2*r) (-(r:Int)) := by
  rw [apex,shrink_eq]
  simp [window]

private theorem two (op : Bin) (x : Line) (t : Nat) (i : Int) :
    run op x (t+2) i = g op (run op x t i) (run op x t (i+1)) (run op x t (i+2)) := by
  simp only [run,next,g,Int.add_assoc]
  rfl

theorem reach_abs {op : Bin} {z : Fin 2} (hz : ∀ a, op z a = z ∧ op a z = z)
    (x : Line) (t : Nat) (i p : Int) (hl : i ≤ p) (hr : p ≤ i+t) (hp : x p = z) :
    run op x t i = z := by
  induction t generalizing i with
  | zero => rw [show i = p by omega]; exact hp
  | succ t ih =>
    rw [run,next]
    by_cases h : p ≤ i+t
    · rw [ih i hl h]; exact (hz _).1
    · rw [ih (i+1) (by omega) (by omega)]; exact (hz _).2

private theorem first_pair {op : Bin} (h : Left op) (x : Line) (n : Nat) (i : Int) :
    run op x (n+1) i = op (x i) (x (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [two,h]; exact ih

private theorem last_pair {op : Bin} (h : Right op) (x : Line) (n : Nat) (i : Int) :
    run op x (n+1) i = op (x (i+n)) (x (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [run,next]
  | succ n ih =>
    rw [two,h]
    have he := ih (i+1)
    rw [show i + 1 + n = i + (↑(n+1:Nat) : Int) by omega] at he
    rw [run,next,show i+1+1=i+2 by omega] at he
    exact he

/-- Four successive binary layers coincide with two layers shifted one site. -/
private theorem fixed {op : Bin} (h : Stable op) (x : Line) (n : Nat) (i : Int) :
    run op x (n+4) i = run op x (n+2) (i+1) := by
  rw [two op x (n+2),two op x n,two op x n,two op x n]
  simp only [Int.add_assoc,show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,
    show (2:Int)+1=3 by decide,show (2:Int)+2=4 by decide]
  exact h _ _ _ _ _

private theorem central {op : Bin} (h : Stable op) (x : Line) (n : Nat) (i : Int) :
    run op x (2*(n+1)) i = run op x 2 (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n.succ+1)=2*n+4 by omega, fixed h, show 2*n+2=2*(n+1) by omega, ih]
    rw [show i+1+n=i+(↑(n+1:Nat):Int) by omega]

private theorem skip_layers {op : Bin} (h : Skip op) (x y : Line)
    (n : Nat) (i : Int) (he : ∀ j : Int, j%2=i%2 → x j = y j) :
    run op x (2*n) i = run op y (2*n) i := by
  induction n generalizing i with
  | zero => exact he i rfl
  | succ n ih =>
    rw [show 2*n.succ=2*n+2 by omega, two,two, ih i he, ih (i+2) (by intro j hj; exact he j (by omega))]
    exact h _ _ _ _

/-- A sufficient criterion for equality for each binary table, without any
restriction on its seed or on the alphabet represented by the seed. -/
theorem agree (op : Bin) (x y : Line) {r : Nat} (hr : 2 ≤ r) (heven : r % 2 = 0)
    (supp : ∀ z : Fin 2, (∃ j : Int, -(r:Int) ≤ j ∧ j ≤ r ∧ x j = z) ↔
      (∃ j : Int, -(r:Int) ≤ j ∧ j ≤ r ∧ y j = z))
    (border : ∀ j : Int, j ≤ 1 ∨ (r:Int)-1 ≤ j → x j = y j)
    (par : ∀ j : Int, j % 2 = 0 → x j = y j) : apex op r x = apex op r y := by
  rw [apex_eq,apex_eq]
  rcases classify op with ⟨z,hz⟩ | hl | hd | hs | ht
  · by_cases found : ∃ j : Int, -(r:Int) ≤ j ∧ j ≤ r ∧ x j = z
    · obtain ⟨i,hi,hi',hxi⟩ := found
      obtain ⟨j,hj,hj',hyj⟩ := (supp z).mp ⟨i,hi,hi',hxi⟩
      rw [reach_abs hz x (2*r) _ i hi (by omega) hxi,
        reach_abs hz y (2*r) _ j hj (by omega) hyj]
    · have hny := mt (supp z).mpr found
      rw [← apex_eq,← apex_eq]
      apply apex_congr
      intro i hi hi'
      have hx : x i ≠ z := fun e => found ⟨i,hi,hi',e⟩
      have hy : y i ≠ z := fun e => hny ⟨i,hi,hi',e⟩
      omega
  · rw [show 2*r = (2*r-1)+1 by omega, first_pair hl, first_pair hl,
      border _ (.inl (by omega)), border _ (.inl (by omega))]
  · rw [show 2*r = (2*r-1)+1 by omega, last_pair hd, last_pair hd,
      border _ (.inr (by omega)), border _ (.inr (by omega))]
  · exact skip_layers hs x y r _ (fun j hj => par j (by omega))
  · rw [show 2*r=2*((r-1)+1) by omega, central ht, central ht]
    rw [show -(r:Int) + (↑(r-1:Nat):Int) = -1 by omega]
    change g op (x (-1)) (x 0) (x 1) = g op (y (-1)) (y 0) (y 1)
    rw [border (-1) (.inl (by omega)),border 0 (.inl (by omega)),border 1 (.inl (by omega))]
end Cone
