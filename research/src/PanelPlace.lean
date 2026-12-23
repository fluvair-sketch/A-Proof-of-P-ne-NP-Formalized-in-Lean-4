import ApexCount

/-! One finite layout for every observation. No query is an argument of the formula printer. The three lanes share the same n data variables. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

abbrev Lane := Fin 3
abbrev Test (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 3)
abbrev Sheet (n : ℕ) := Test n → Bool
theorem tests (n : ℕ) : Fintype.card (Test n)=n.choose 3 := by
  simp [Test]
theorem sheets (n : ℕ) : Fintype.card (Sheet n)=2^(n.choose 3) := by
  rw [Fintype.card_fun,Fintype.card_bool,tests]
theorem three (e : Test n) : e.val.card=3 := (Finset.mem_powersetCard.mp e.2).2
def atLane (e : Test n) : Lane ↪o Fin n := e.val.orderEmbOfFin (three e)
theorem membership (e : Test n) (i : Fin n) : i∈e.val ↔ ∃ j, atLane e j=i := by
  change i∈(e.val : Set (Fin n)) ↔ i∈Set.range (atLane e)
  rw [atLane,Finset.range_orderEmbOfFin]
theorem into {e f : Test n} (h : ∀ j, ∃ k, atLane e j = atLane f k) : e=f := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (by rw [three,three])
  intro x hx
  obtain ⟨j,rfl⟩ := (membership _ _).mp hx
  obtain ⟨k,t⟩ := h j
  exact (membership _ _).mpr ⟨k,t.symm⟩

abbrev Layout (n m : ℕ) := Fin n ↪ Fin m × Fin m
def grid (p : 0<m) (h : n≤m*m) : Layout n m where
  toFun i := (⟨i.val/m,(Nat.div_lt_iff_lt_mul p).mpr (i.isLt.trans_le h)⟩,
    ⟨i.val%m,Nat.mod_lt _ p⟩)
  inj' := by
    intro i j e
    have f := congrArg (fun w : Fin m × Fin m => w.2.val+m*w.1.val) e
    exact Fin.ext ((Nat.mod_add_div i.val m).symm.trans (f.trans (Nat.mod_add_div j.val m)))

abbrev Port (n m : ℕ) := Fin n ⊕ Fin 11 ⊕ (Fin 3 × Lane × Fin m)
abbrev State (n m : ℕ) := Port n m → Bool
def data (i : Fin n) : Port n m := .inl i
def bit (i : Fin 11) : Port n m := .inr (.inl i)
def bank (k : Fin 3) (j : Lane) (i : Fin m) : Port n m := .inr (.inr (k,j,i))
def row (j : Lane) (i : Fin m) : Port n m := bank 0 j i
def col (j : Lane) (i : Fin m) : Port n m := bank 1 j i
def via (j : Lane) (i : Fin m) : Port n m := bank 2 j i
def coord : Port n m → ℕ
  | .inl i => i.val
  | .inr (.inl i) => n+i.val
  | .inr (.inr (k,j,i)) => n+11+(3*k.val+j.val)*m+i.val

theorem size (n m : ℕ) : Fintype.card (Port n m) = n+11+9*m := by
  simp [Port,Lane]; omega
theorem loc (w : Port n m) : coord w < n+11+9*m := by
  rcases w with i|i|⟨k,j,i⟩
  · simp only [coord];omega
  · simp only [coord];omega
  have h : (3*k.val+j.val)*m≤8*m := Nat.mul_le_mul_right _ (by omega)
  simp only [coord];omega

private theorem unique {a b : ℕ} {i j : Fin m} (h : a*m+i.val=b*m+j.val) :
    a=b ∧ i=j := by
  have l (u v : ℕ) (t : u<v) : u*m + m ≤ v*m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m t
  have e : a=b := by
    rcases lt_trichotomy a b with r|r|r
    · have := l _ _ r;omega
    · exact r
    · have := l _ _ r;omega
  subst b;exact ⟨rfl,Fin.ext (by omega)⟩

theorem distinct : Function.Injective (coord (n:=n) (m:=m)) := by
  intro a b e
  rcases a with a|a|⟨k,j,i⟩ <;> rcases b with b|b|⟨u,v,w⟩ <;>
    simp only [coord,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at *
  all_goals first | omega | skip
  have r : (3*k.val+j.val)*m+i.val=(3*u.val+v.val)*m+w.val := by omega
  obtain ⟨d,f⟩ := unique r
  have hj : j.val<3 := j.isLt
  have hv : v.val<3 := v.isLt
  have ku : k.val=u.val := by omega
  have jv : j.val=v.val := by omega
  exact ⟨Fin.ext ku,Fin.ext jv,f⟩

def pull (a : TotalAssignment) : State n m := a ∘ coord
def push (a : State n m) : TotalAssignment := fun i =>
  decide (∃ t, coord t=i ∧ a t=true)
theorem section_eq (a : State n m) : pull (push a) = a := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [pull,Function.comp_apply,push,decide_eq_true_eq,
    distinct.eq_iff,exists_eq_left]

end
end KnotRoundTrip.Next.Shore.Panel
