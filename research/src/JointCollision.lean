import JointMonitor

/-! Lower bound for an arbitrary *finite menu* of deciders, each
reading the full board by its own strategy. All answers, on all four
splices, must agree below the aggregate budget. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset
open scoped Classical
noncomputable section

variable {A : Type} {c x h N : ℕ} {R : A → A → Prop} {L : Language}
theorem charge [Fintype A] (card : Fintype.card A=2^h)
    (r : Evidence c R x) (diag : ∀ a b, R a b → a=b) : h*c≤x := by
  obtain ⟨f,cap,sep⟩ := r
  have free (i) : Inside.Coding.independent (f i) :=
    fun a b t => diag a b (sep _ _ _ t).2
  have rate (i) := Inside.Coding.clean_rate (f i) (free i) (by decide : 0<2) card
  have total := Finset.prod_le_prod (s:=univ) (fun i _ => rate i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul,sum_comm] at total
  have e := total.trans (Nat.pow_le_pow_right (by decide : 0<2) (Finset.sum_le_sum
    (s:=univ) (fun a _ => cap a)))
  rw [sum_const,card_univ,smul_eq_mul,card,←pow_mul] at e
  have u := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  rw [mul_left_comm h] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos _)

variable {J : Type} {T : J → Language}
def jointly (p : Dense.Printed L A N c) (T : J → Language) (B : Finset J) (a b : A) :=
  ∀ j∈B, reads p (T j) a b

theorem menu (p : Dense.Printed L A N c) (d : ∀ j, Test (T j)) (B : Finset J) :
    Evidence c (jointly p T B) (∑ j∈B,cost (d j) N c) := by
  induction B using Finset.induction_on with
  | empty =>
    have e : jointly p T ∅=(fun _ _ : A => True) := by
      funext a b;simp [jointly]
    rw [e,sum_empty];exact empty _ _
  | insert j B hj ih =>
    have e : jointly p T (insert j B)=(fun a b => reads p (T j) a b ∧ jointly p T B a b) := by
      funext a b;simp [jointly]
    rw [e,sum_insert hj]
    exact join (one p (d j)) ih

theorem collision [Fintype A] (card : Fintype.card A=2^h) (p : Dense.Printed L A N c)
    (d : ∀ j, Test (T j)) (B : Finset J) (low : (∑ j∈B,cost (d j) N c)<h*c) :
    ∃ a b, a≠b ∧ jointly p T B a b := by
  by_contra no
  have all (a b) (e : jointly p T B a b) : a=b :=
    Classical.byContradiction fun n => no ⟨a,b,n,e⟩
  exact (not_lt_of_ge (charge card (menu p d B) all)) low

/-- Any joint Boolean postprocessing is allowed. The common vector
cannot give both membership answers inside a true collision. -/
theorem outside [Fintype A] (card : Fintype.card A=2^h) (p : Dense.Printed L A N c)
    (d : ∀ j, Test (T j)) (B : Finset J) (low : (∑ j∈B,cost (d j) N c)<h*c) :
    ∃ a b, p.input a b∈L ∧ p.input a a∉L ∧
      ∀ j∈B, (p.input a b∈T j ↔ p.input a a∈T j) ∧
        (p.input a b∈T j ↔ p.input b a∈T j) ∧ (p.input a b∈T j ↔ p.input b b∈T j) := by
  obtain ⟨a,b,t,e⟩ := collision card p d B low
  refine ⟨a,b,(p.truth _ _).mpr t,mt (p.truth _ _).mp (fun h => h rfl),?_⟩
  intro j r
  obtain ⟨u,v,w⟩ := e j r
  exact ⟨v.symm,v.symm.trans w,v.symm.trans u⟩

end
end KnotRoundTrip.Next.JointObservation
