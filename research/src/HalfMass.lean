import OrbitEight
import ContextLimit

/-!
# The optimal dominated global mass in the infinite parity-only experiment

We count masses in sixteenths. All ensembles here are finite rational
subdistributions on complete assignments. The upper bound uses just the
root event and therefore also bounds arbitrary measures by finite additivity.
This is not a claim about the Pauli lift's narrower joint support.
-/
namespace HalfMass
open OrbitEight DoubleRail MagicGrid Finset
open scoped Classical
noncomputable section

/-- Sixteenths allowed per realized event of each uniform parity star. -/
def price : Vertex → ℕ
  | .base c => if c=hub then 1 else 4
  | .level 0 _ => 4
  | .level (_+1) _ => 2

/-- Three slots at ordinary PM contexts and the first layer. Four at
interior layers. Five at the hub. A dummy slot is always zero. -/
def event (v : Vertex) (X : Board) : List Bool :=
  let r := DoubleRail.read X v
  [r.triple 0,r.triple 1,r.triple 2,r.l0,r.l1,r.r0,r.r1]

def good (X : Board) := RootGap.ports X ∧ ∀ v, okAt X v

def sub {I : Type} [Fintype I] (x : I → Board) (w : I → ℚ) :=
  (∀ i, good (x i)) ∧ (∀ i, 0 ≤ w i) ∧ ∀ v i,
    (∑ j, if event v (x j) = event v (x i) then w j else 0) ≤ (price v : ℚ)

def key (X : Board) : Seed := invert (see X.core hub) (X.link 0 false false)

theorem inject_root {X Y : Board} (hx : good X) (hy : good Y) (h : key X = key Y) :
    event (.base hub) X = event (.base hub) Y := by
  have eq (Z : Board) (hz : good Z) : DoubleRail.read (orbit (key Z)) (.base hub) =
      DoubleRail.read Z (.base hub) := by
    have form : DoubleRail.read Z (.base hub) = RootGap.record (see Z.core hub)
        (Z.link 0 false false) (Z.link 0 false true) := rfl
    exact (full_root ⟨Z,hz.1,hz.2,form⟩).trans form.symm
  unfold event
  rw [← eq X hx,← eq Y hy,h]

theorem bound {I : Type} [Fintype I] {x : I → Board} {w : I → ℚ} (h : sub x w) :
    (∑ i, w i) ≤ (8:ℚ) := by
  let f (s : Seed) (i : I) := if key (x i) = s then w i else 0
  have one (s : Seed) : (∑ i, f s i) ≤ (1:ℚ) := by
    by_cases hit : ∃ j, key (x j) = s
    · obtain ⟨j,rfl⟩ := hit
      have cap := h.2.2 (.base hub) j
      have e : price (.base hub) = 1 := rfl
      rw [e,Nat.cast_one] at cap
      refine le_trans (sum_le_sum ?_) cap
      intro i _
      unfold f
      split
      next a => rw [ite_eq_left (inject_root (h.1 i) (h.1 j) a)]
      next => split
              · exact h.2.1 _
              · exact le_rfl
    · have empty : ∀ i, f s i = 0 := fun i => ite_eq_right (fun eq => hit ⟨i,eq⟩)
      simp [empty]
  have hh := sum_le_sum (s:=univ) (fun s _ => one s)
  rw [sum_comm] at hh
  simpa [f,Seed,Fintype.card_prod] using hh

/-- The seed is determined by each of the degree-four records. -/
private theorem cycle_inj (s t : Seed) (i : ℕ) (a : Bool)
    (e : event (.level (i+1) a) (orbit s) = event (.level (i+1) a) (orbit t)) : s=t := by
  have recover (u v : OrbitEight.Seed) (k : ℕ) (eq : drive u k = drive v k) : u=v := by
    induction k with
    | zero =>
      have h0 := congrFun (congrFun eq false) false
      have h1 := congrFun (congrFun eq false) true
      have h2 := congrFun (congrFun eq true) false
      exact Prod.ext h0 (Prod.ext h1 h2)
    | succ k ih =>
      apply ih
      exact (cycle _).symm.trans ((congrArg (fun M => turn (turn (turn M))) eq).trans (cycle _))
  apply recover s t i
  simp only [event,DoubleRail.read,orbit,List.cons.injEq,true_and,and_true] at e
  rcases e with ⟨h0,h1,h2,h3⟩
  rw [OrbitEight.next,OrbitEight.next] at h2 h3
  simp only [turn,Bool.xor_false,Bool.xor_true] at h2 h3
  have h4 := (by decide : ∀ a b : Bool, (!a) = (!b) → a=b) _ _ h3
  funext b c
  cases a <;> cases b <;> cases c <;> first | exact h0 | exact h1 | exact h2 | exact h4

private theorem small_base (c : Context) (s t : Seed)
    (e : event (.base c) (orbit s) = event (.base c) (orbit t))
    (same : s.2.1 = t.2.1) : s=t := by
  have line : see (grid s) c = see (grid t) c := by
    change event (.base c) (orbit s) = event (.base c) (orbit t) at e
    simp only [event,DoubleRail.read,orbit,List.cons.injEq] at e
    funext i
    have j := (by decide : ∀ r : Idx, r=0 ∨ r=1 ∨ r=2) i
    rcases j with j|j|j <;> subst i
    · exact e.1
    · exact e.2.1
    · exact e.2.2.1
  have got (i : Idx) : vector s i = vector t i := by
    obtain ⟨a,j⟩ := c
    have p := congrFun line (i-j)
    cases a <;> simpa [see,grid] using p
  exact Prod.ext (got 0) (Prod.ext same (got 1))

private def extra (v : Vertex) (s : Seed) := match v with
  | .base _ => s.2.1
  | .level _ false => s.2.2
  | .level _ true => s.1

private theorem small_first (a : Bool) (s t : Seed)
    (e : event (.level 0 a) (orbit s) = event (.level 0 a) (orbit t))
    (same : extra (.level 0 a) s = extra (.level 0 a) t) : s=t := by
  have finite : ∀ a : Bool, ∀ s t : Seed,
      event (.level 0 a) (orbit s) = event (.level 0 a) (orbit t) →
      extra (.level 0 a) s = extra (.level 0 a) t → s=t := by decide
  exact finite a s t e same

private theorem root_inj (s t : Seed)
    (e : event (.base hub) (orbit s) = event (.base hub) (orbit t)) : s=t := by
  have finite : ∀ s t : Seed, event (.base hub) (orbit s) = event (.base hub) (orbit t) → s=t := by decide
  exact finite _ _ e

private theorem feasible (v : Vertex) (i : Seed) :
    ((univ.filter fun j => event v (orbit j) = event v (orbit i)).card) ≤ price v := by
  let S := univ.filter fun j => event v (orbit j) = event v (orbit i)
  have hit (j : Seed) (hj : j ∈ S) := (mem_filter.mp hj).2
  have single (inj : ∀ j : Seed, event v (orbit j) = event v (orbit i) → j=i) : S.card ≤ 1 :=
    card_le_one.mpr fun j hj k hk => (inj _ (hit _ hj)).trans (inj _ (hit _ hk)).symm
  have double (inj : ∀ j k : Seed, event v (orbit j) = event v (orbit k) →
      extra v j = extra v k → j=k) : S.card ≤ 2 := by
    have sub : Set.InjOn (extra v) (S : Set Seed) := fun j hj k hk =>
      inj j k ((hit _ hj).trans (hit _ hk).symm)
    rw [← card_image_of_injOn sub]
    exact (card_le_univ _).trans (by decide)
  cases v with
  | base c =>
    by_cases h : c=hub
    · subst c; exact single (fun j => root_inj j i)
    · rw [price,ite_eq_right h]
      exact (double (small_base _)).trans (by decide)
  | level k a =>
    cases k with
    | zero => exact (double (small_first _)).trans (show 2 ≤ 4 by decide)
    | succ k => exact (single (fun j => cycle_inj j i _ _)).trans (show 1 ≤ 2 by decide)

theorem achieved : sub orbit (fun _ => 1) ∧ (∑ _i : Seed, (1:ℚ)) = 8 := by
  refine ⟨⟨lawful,fun _ => zero_le_one,?_⟩,by simp [Seed,Fintype.card_prod]⟩
  intro v i
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (feasible v i)
end
end HalfMass
