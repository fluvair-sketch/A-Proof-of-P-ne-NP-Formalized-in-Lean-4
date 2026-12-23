import JointCollision
import Complexitylib.Classes.P.NormalForm

/-! The little-o condition quantifies over actual time and decision
space bounds of one fixed standard machine. At a given input length the
recorder is mathematical and can depend on that length. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset
open scoped Classical
noncomputable section

def light (w : ℕ → ℕ) : Set Language :=
  {D | ∃ d : Test D, ∀ r : ℕ, ∃ m : ℕ, ∀ n≥m,
    r*((d.space n+1)*d.time n)*w n<n^2}

structure Case (L : Language) where
  A : Type
  finite : Fintype A
  N : ℕ
  c : ℕ
  h : ℕ
  count : @Fintype.card A finite=2^h
  data : Dense.Printed L A N c

structure Schedule (L : Language) (w : ℕ → ℕ) where
  row : ℕ → Case L
  coefficient : ℕ
  fits : ∀ k, 0<k → k≤(row k).N ∧ k≤(row k).h ∧
    (row k).N^2≤coefficient * w (row k).N * ((row k).h*(row k).c)

variable {w : ℕ → ℕ} {D L : Language}

theorem poly (w : ℕ → ℕ) (nz : ∀ n, 0<w n) : light w ⊆ P := by
  rintro D ⟨d,h⟩
  obtain ⟨m,a⟩ := h 1
  let U := ∑ i∈range m,d.time i
  let p : Polynomial ℕ := Polynomial.C U+Polynomial.X^2
  refine mem_P_iff_decidesInTime_polynomial.mpr ⟨d.n,d.machine,p,
    TM.DecidesInTime.mono ?_ d.proof.2⟩
  intro n
  rw [show p.eval n=U+n^2 by simp [p]]
  by_cases t : n<m
  · have b : d.time n≤U := single_le_sum (s:=range m)
      (f:=d.time) (fun _ _ => Nat.zero_le _) (mem_range.mpr t)
    omega
  have u := a n (le_of_not_gt t)
  rw [one_mul] at u
  have b : d.time n≤(d.space n+1)*d.time n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (b.trans ((Nat.le_mul_of_pos_right _ (nz n)).trans u.le)).trans (Nat.le_add_left _ _)

theorem bit_bound (d : Test D) (n : ℕ) :
    (Multiple.exponent d.machine (d.space n)+1)*d.time n ≤
      (Multiple.constant d.machine+1)*((d.space n+1)*d.time n) := by
  rw [←mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add (Multiple.linear _ _) (by omega)

variable (q : Schedule L w)

def uniformOn (D : Language) :=
  ∃ k₀, ∀ k≥k₀, ∀ a b u v : (q.row k).A,
    (q.row k).data.input a b∈D ↔ (q.row k).data.input u v∈D

def observed := light w ∪ {D | uniformOn q D}

theorem budget (d : Test D) (r k : ℕ) (p : 4*r≤(q.row k).h)
    (positive : 0<k)
    (tiny : let N := (q.row k).N
            (2*r*q.coefficient*(Multiple.constant d.machine+1))*
              ((d.space N+1)*d.time N)*w N<N^2) :
    r*cost d (q.row k).N (q.row k).c < (q.row k).h*(q.row k).c := by
  let m := q.row k
  let N := m.N
  let a := (Multiple.exponent d.machine (d.space N)+1)*d.time N
  have u : q.coefficient*w N*(2*r*a)<q.coefficient*w N*(m.h*m.c) := by
    calc
      _ ≤ q.coefficient*w N*(2*r*((Multiple.constant d.machine+1)*
        ((d.space N+1)*d.time N))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bit_bound d N))
      _ = (2*r*q.coefficient*(Multiple.constant d.machine+1))*
            ((d.space N+1)*d.time N)*w N := by ring
      _ < N^2 := tiny
      _ ≤ _ := (q.fits k positive).2.2
  have h := Nat.lt_of_mul_lt_mul_left u
  have t : 4*r*m.c≤m.h*m.c := Nat.mul_le_mul_right _ p
  change r*(a+2*m.c)<m.h*m.c
  nlinarith

theorem test (h : D∈observed q) (r : ℕ) :
    ∃ n : ℕ, ∀ k≥n,
      ∃ x, r*x<(q.row k).h*(q.row k).c ∧ Evidence (q.row k).c (reads (q.row k).data D) x := by
  rcases h with ⟨d,t⟩|⟨m,p⟩
  · obtain ⟨m,l⟩ := t (2*r*q.coefficient*(Multiple.constant d.machine+1))
    refine ⟨max (m+1) (4*r),fun k ge => ?_⟩
    have pos : 0<k := by omega
    obtain ⟨u,v,_⟩ := q.fits k pos
    exact ⟨_,budget q d r k (by omega) pos (l _ (by omega)),one _ _⟩
  refine ⟨m+1,fun k ge => ?_⟩
  have yes := p k (by omega)
  obtain ⟨a,_,v⟩ := q.fits k (by omega)
  have big : 0<(q.row k).h*(q.row k).c := by
    by_contra! bad
    rw [show (q.row k).h*(q.row k).c=0 by omega,mul_zero] at v
    have hi : 0<(q.row k).N^2 := Nat.pow_pos (by omega)
    omega
  exact ⟨0,by simpa using big,fun _ _ => [],fun _ => by simp,fun _ _ _ _ =>
    ⟨rfl,yes _ _ _ _,yes _ _ _ _,yes _ _ _ _⟩⟩

end
end KnotRoundTrip.Next.JointObservation
