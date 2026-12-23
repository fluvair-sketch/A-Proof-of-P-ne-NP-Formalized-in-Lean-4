import Difficulty

/-! # Coupled binary histories on two opposite real forced branches

`b` is the orientation of a source, `a` is an encoder's control bit. They
are different variables. An edge has to preserve the former on the path
that is used. No global safety or computability hypothesis is implicit.
-/
namespace Tapes
open PNP LivePairs LiveFork FixedTests Filter Topology
open PNP.PrefixLanguage (Word)
open scoped Classical
noncomputable section

abbrev Tape := ℕ → Bool
abbrev Duo := Bool → Tape

def agree (u v : Tape) (n : ℕ) := ∀ i < n, u i = v i
def cylinder (u : Tape) (n : ℕ) := {v | agree u v n}
def same (x y : Duo) (n : ℕ) := ∀ b, agree (x b) (y b) n

theorem open_tape (u : Tape) (n : ℕ) : IsOpen (cylinder u n) := by
  induction n with
  | zero => simp [cylinder,agree]
  | succ n ih =>
    have e : cylinder u (n+1) = cylinder u n ∩ {v : Tape | v n = u n} := by
      ext v
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), (h n (by omega)).symm⟩
      · intro h i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
        · exact Eq.symm h.2
        · exact h.1 _ lt
    rw [e]
    have ev : Continuous (fun v : Tape => v n) := continuous_apply n
    exact ih.inter ((isOpen_discrete ({u n} : Set Bool)).preimage ev)

theorem open_duo (x : Duo) (n : ℕ) : IsOpen {y | same x y n} := by
  have e : {y | same x y n} = (fun y : Duo => y false) ⁻¹' cylinder (x false) n ∩
      (fun y : Duo => y true) ⁻¹' cylinder (x true) n := by
    ext y
    exact ⟨fun h => ⟨h false,h true⟩, fun h b => by cases b; exact h.1; exact h.2⟩
  rw [e]
  exact ((open_tape _ _).preimage (continuous_apply _)).inter
    ((open_tape _ _).preimage (continuous_apply _))

theorem shorter {n m : ℕ} {x y : Duo} (h : same x y n) (le : m ≤ n) : same x y m :=
  fun b i hi => h b i (hi.trans_le le)

theorem combine {n : ℕ} {x y z : Duo} (h : same x y n) (g : same y z n) : same x z n :=
  fun b i hi => (h b i hi).trans (g b i hi)

structure Loom where
  root : Bool → Query
  step : Bool → Bool → ℕ → Query → Query
  level : ℕ → ℕ
  deep : ∀ i, i ≤ level i

namespace Loom
variable (M : Loom)

def run (b : Bool) (u : Tape) : ℕ → Query
  | 0 => M.root b
  | i+1 => M.step b (u i) i (run b u i)

theorem run_agree (b : Bool) {u v : Tape} {n : ℕ} (h : agree u v n) :
    M.run b u n = M.run b v n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [run,run,h i (Nat.lt_succ_self _),ih (fun j hj => h j (by omega))]

def trace (b : Bool) (u : Tape) (n : ℕ) := view (M.level n) (M.run b u n)

def good (x : Duo) (n : ℕ) :=
  (∀ b, Forced (M.run b (x b) n) b) ∧ M.trace false (x false) n = M.trace true (x true) n

def compatible (u v : Tape) :=
  (∀ i, Forced (M.run false u i) false) ∧ (∀ i, Forced (M.run true v i) true) ∧
    M.trace false u = M.trace true v

def pairs : Set Duo := {x | ∀ i, M.good x i}
def side (b : Bool) : Set Tape := (fun x : Duo => x b) '' M.pairs

theorem pair_iff (x : Duo) : x ∈ M.pairs ↔ M.compatible (x false) (x true) := by
  constructor
  · exact fun h => ⟨fun i => (h i).1 false,fun i => (h i).1 true,funext fun i => (h i).2⟩
  · rintro ⟨l,r,e⟩ i
    exact ⟨fun b => by cases b;exact l i;exact r i,congrFun e i⟩

/-- If there is no extra joint test, the two legal fibers over a fixed
transcript form a rectangle. In particular three corners force the fourth. -/
theorem rectangle {u v s t : Tape} (a : M.compatible u v)
    (c : M.compatible s v) (d : M.compatible s t) : M.compatible u t :=
  ⟨a.1,d.2.1,a.2.2.trans (c.2.2.symm.trans d.2.2)⟩

/-- Matching is demanded on the full past, not just at the last index. -/
theorem transfer {x y : Duo} {n : ℕ} (h : same x y n) (g : M.good x n) : M.good y n := by
  refine ⟨fun b => ?_,?_⟩
  · rw [← M.run_agree b (h b)]; exact g.1 b
  · unfold trace
    rw [← M.run_agree false (h false),← M.run_agree true (h true)]
    exact g.2

theorem closed_pairs : IsClosed M.pairs := by
  apply isClosed_of_closure_subset
  intro x hx n
  obtain ⟨y,hxy,hy⟩ := mem_closure_iff.mp hx _ (open_duo x n) (fun _ _ _ => rfl)
  exact M.transfer (fun b i le => (hxy b i le).symm) (hy n)

theorem closed_side (b : Bool) : IsClosed (M.side b) :=
  (M.closed_pairs.isCompact.image (continuous_apply b)).isClosed

/-- If every finite prefix of requirements is jointly feasible, one pair
of infinite histories realizes them. Choices cannot be spliced by sign. -/
theorem joint_limit : M.pairs.Nonempty ↔ ∀ n : ℕ, ∃ x, ∀ i ≤ n, M.good x i := by
  constructor
  · exact fun ⟨x,h⟩ _ => ⟨x,fun i _ => h i⟩
  · intro h
    choose y hy using h
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have stable (b : Bool) (j : ℕ) : ∃ a : Bool, ∀ᶠ i in U, y i b j = a := by
      apply (Ultrafilter.eventually_exists_iff (f:=U) (P:=fun a i => y i b j = a)).mp
      exact Eventually.of_forall fun i => ⟨_,rfl⟩
    choose x hx using stable
    refine ⟨x,fun n => ?_⟩
    have joint : ∀ᶠ i in U, same (y i) x n := by
      apply eventually_all.mpr
      intro b
      exact ((eventually_all_finset (Finset.range n)).mpr (fun j _ => hx b j)).mono
        (fun i hi j lt => hi j (Finset.mem_range.mpr lt))
    obtain ⟨i,m,ge⟩ := (joint.and ((eventually_ge_atTop n).filter_mono hU)).exists
    exact M.transfer m (hy _ _ ge)

theorem source (h : M.pairs.Nonempty) : ArithmeticTransfer.SourceTransfer := by
  obtain ⟨x,hx⟩ := h
  apply one_switch.mpr
  apply (OnePoint.same_limit _ _).mpr
  intro n
  exact ⟨_,(hx n).1 false,_,(hx n).1 true,lower (M.deep n) (hx n).2⟩
end Loom
end
end Tapes
