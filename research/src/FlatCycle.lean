import FlatLocal

/-! A zero displacement registration on every central triangle at once, for all inputs. All four edges are the identity on row indices, including the continuation to the second gate. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {p : Key} {s : Four}
theorem central (z : W) : scheme z hub = ordinary 0 1 2 := rfl
theorem at_left (z : W) (j : ℕ) (p : Key) :
    scheme z (left j p)=solo 0 1 (label z p j) := by
  rw [scheme,left]
  dsimp only
  rw [kindH];rfl
theorem at_right (z : W) (j : ℕ) (p : Key) :
    scheme z (right j p)=solo 0 2 (label z p j) := by
  rw [scheme,right]
  dsimp only
  rw [kindH];rfl
theorem at_last (z : W) (j : ℕ) (p : Key) :
    scheme z (last j p)=solo 2 2 (label z p j) := by
  rw [scheme,last]
  dsimp only
  rw [kindH,kindY]
  change duo 2 (label z p j) (label z p j)=_
  rw [duo,ite_eq_left rfl]

theorem axes (u v : Fin 4) (p : Key) (s : Four) :
    (solo u v p s).1 = (ordinary 0 1 2 s).1 := by fin_cases s <;> rfl
theorem exact_H : ∀ (u v : Fin 4) (p : Key) (s : Four),
    light (solo u v p s) p=decide (same2 (ordinary 0 1 2 s).1 p) := by
  decide +kernel
theorem pulse (u v : Fin 4) (p : Key) :
    Quartet.ticks (fun s => light (solo u v p s) p)=1 := by
  simp_rw [exact_H]
  exact (by decide : ∀ q : Key,
    Quartet.ticks (fun s => decide (same2 (ordinary 0 1 2 s).1 q))=1) p
def routes (z : W) (j : ℕ) : Quartet.Routes (table z) j where
  enter _ := Equiv.refl _
  hand _ := Equiv.refl _
  exit _ := Equiv.refl _
  branch _ := Equiv.refl _
  fromCore := by
    intro p s
    simp only [table,at_left,central,Equiv.refl_apply]
    exact ⟨congrArg (fun q : Key => q.1) (axes 0 1 (label z p j) s),
      congrArg (fun q : Key => q.2.1) (axes 0 1 (label z p j) s)⟩
  overH := by
    intro p s
    simp only [table,at_right,at_left,Equiv.refl_apply,first_lamp,exact_H]
    fin_cases s <;> exact ⟨rfl,trivial⟩
  toCore := by
    intro p s
    simp only [table,at_right,central,Equiv.refl_apply]
    fin_cases s <;> exact ⟨rfl,rfl⟩
  overY := by
    intro p s
    simp only [table,at_right,at_last,Equiv.refl_apply,first_lamp,exact_H]
    fin_cases s <;> exact ⟨rfl,trivial⟩

theorem still (z : W) (j : ℕ) : (routes z j).V=0 := by
  have k (p) (i) : (routes z j).atEnd p i=i := rfl
  simp [Quartet.Routes.V,k,Quartet.Traffic.crossing]
theorem spend (z : W) (j : ℕ) : Quartet.cost (table z) j=4 := by
  have f (p) : Quartet.ticks (Quartet.pick (table z) (last j p) (gateY j p)) =
      if red p then 1 else 0 := by
    change Quartet.ticks (fun s => chart z (scheme z (last j p) s) (gateY j p))=_
    simp_rw [at_last,second_lamp]
    by_cases d : red p
    · simp only [ite_eq_left d]
      exact pulse 2 2 (label z p j)
    simp [Quartet.ticks,d]
  unfold Quartet.cost
  simp_rw [f]
  simp only [Key,Fintype.sum_prod_type,Fintype.sum_bool]
  decide

end
end KnotRoundTrip.Next.AnyTicket.Flat
