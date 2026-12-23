import VLLocalWindow

/-!
Every fixed positive tolerance of dyadic form can be met at a high
enough level, on all lengths at once. The same fact gives an
unbounded lower bound on the integer mass of any contradiction.
This does not construct a zero-tolerance reader.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open LivePairs (Query view yes)
open Inventory (domain defect)
variable {k L d : ℕ} {u v : Query} {x : Letter → ℝ}

def unit (d : ℕ) : ℝ := 1/2^(d+1)
def value (d t : ℕ) := ((2:ℝ)^(t+1)-1)*unit d

theorem positive (d : ℕ) : 0<unit d := by unfold unit;positivity

theorem start (d : ℕ) : value d 0=unit d := by unfold value;ring

theorem top (d : ℕ) : value d d+unit d=1 := by
  unfold value unit
  have nz : (2:ℝ)^(d+1)≠0 := by positivity
  field_simp
  ring

theorem step (d t : ℕ) : value d (t+1) = 2*value d t+unit d := by
  unfold value
  rw [pow_succ _ (t+1)]
  ring

theorem increases (d : ℕ) {i j : ℕ} (a : i≤j) : value d i≤value d j :=
  mul_le_mul_of_nonneg_right (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
    (Nat.succ_le_succ a)) le_rfl) (positive _).le

theorem bounds (d : ℕ) (u : Query) : 0≤value d (grade d u) ∧ value d (grade d u)≤1 := by
  have a := increases d (Nat.zero_le (grade d u))
  rw [start] at a
  exact ⟨(positive _).le.trans a,(increases d (grade_le _ _)).trans
    (by linarith only [top d,positive d])⟩

theorem rows (d : ℕ) (u : Query) (a : usable u) :
    value d (grade d u) -
      (if height u=0 then 0 else
        value d (grade d (next u false))+value d (grade d (next u true))) ≤ unit d := by
  by_cases z : height u=0
  · have no : ¬yes u := mt (last z).mpr (a z)
    simp [grade,no,z,start]
  have p := Nat.pos_of_ne_zero z
  rw [ite_eq_right z]
  by_cases b : yes u
  · rcases split p b with c|c
    · have l : grade d (next u false)=d := by simp [grade,c]
      rw [l]
      linarith only [increases d (grade_le d u),(bounds d (next u true)).1,positive d]
    · have l : grade d (next u true)=d := by simp [grade,c]
      rw [l]
      linarith only [increases d (grade_le d u),(bounds d (next u false)).1,positive d]
  · have le (i : Bool) : value d (grade d u) ≤ 2*value d (grade d (next u i))+unit d := by
      rw [← step]
      apply increases
      have nd := mt (parent (u:=u) i) b
      have l := down p i
      rw [grade,grade,ite_eq_right b,ite_eq_right nd]
      omega
    linarith only [le false,le true]

def scores (k d : ℕ) (t : Letter) :=
  if h : ∃ u, view k u=t then value d (grade d (Classical.choose h)) else 0

theorem uniform (d : ℕ) :
    ∃ K, ∀ k≥K, ∃ x : Letter → ℝ, (∀ t, 0≤x t ∧ x t≤1) ∧
      (∀ L, Fits k L x (unit d)) ∧ ∀ u, x (view k u)=value d (grade d u) := by
  obtain ⟨K,h⟩ := visible d
  refine ⟨K,fun k z => ?_⟩
  have read (u : Query) : scores k d (view k u)=value d (grade d u) := by
    have e : ∃ v, view k v=view k u := ⟨u,rfl⟩
    rw [scores,dite_eq_left e,h k z _ _ (Classical.choose_spec e)]
  refine ⟨scores k d,?_,?_,read⟩
  · intro t
    unfold scores
    split
    · exact bounds _ _
    · exact ⟨le_rfl,zero_le_one⟩
  · intro L
    constructor
    · intro u _ w c
      rw [read,grade,ite_eq_left (show yes u from ⟨w,c⟩),top]
    · intro u _ a
      simp only [demand,read]
      exact rows d u a

theorem growing (d : ℕ) :
    ∃ K, ∀ k≥K, ∀ L, (∀ n, Mark k L n → 2^(d+1)≤n+1) ∧
      (∀ T u w m, Circuit k L T u w m → 2^(d+1)≤(∑ i∈T, m i)+1) ∧
      (∀ T u w, Seal k L T u w → d+1≤T.card) ∧
      (∀ u∈Inventory.missed k L, d≤height u) := by
  obtain ⟨K,h⟩ := uniform d
  refine ⟨K,fun k b L => ?_⟩
  obtain ⟨x,_,fits,read⟩ := h k b
  have lower {n : ℕ} (le : 1≤(n:ℝ)*unit d) : 2^(d+1)≤n := by
    unfold unit at le
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at le
    exact_mod_cast le
  refine ⟨fun n t => lower (t.forces (fits L)),
    fun T u w m c => lower (c.lower (fits L)),?_,?_⟩
  · intro T u w s
    obtain ⟨n,t,lim⟩ := s.unroll
    have e := (lower (t.forces (fits L))).trans lim
    exact le_of_not_gt (fun m => not_lt_of_ge e (Nat.pow_lt_pow_right (by decide) m))
  · intro u mem
    obtain ⟨_,no,v,c,eq⟩ := Inventory.wrong.mp mem
    have a : value d (grade d u)=value d (grade d v) := by rw [← read,← read,eq]
    have y := (Inventory.on.mp c).2
    rw [grade,ite_eq_right no,grade,ite_eq_left y] at a
    by_contra! small
    rw [min_eq_right small.le,value,value] at a
    have pe := mul_right_cancel₀ (positive d).ne' a
    have p := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (Nat.succ_lt_succ small)
    have same : (2:ℝ)^(height u+1)=2^(d+1) := by linarith only [pe]
    exact p.ne same

end
end VerifierLift.Local
