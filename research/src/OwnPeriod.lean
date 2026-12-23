import OwnFlow
import Mathlib.Data.Fintype.Pi

/-! One finite prediction table has one preperiod and one
period for all its starts. Conversion to the absolute clock
offset is independent of window length. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM
open scoped Classical
noncomputable section

variable {X : Type} {u p : ℕ} {f : X → X}

structure Repeats (f : X → X) (u p : ℕ) : Prop where
  pos : 0<p
  back : f^[u+p]=f^[u]

theorem eventual [Fintype X] (f : X → X) : ∃ u p, Repeats f u p := by
  obtain ⟨m,n,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i])
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨m,n-m,by omega,by rw [Nat.add_sub_of_le h.le];exact e.symm⟩
  exact ⟨n,m-n,by omega,by rw [Nat.add_sub_of_le h.le];exact e⟩

theorem Repeats.next (a : Repeats f u p) {n} (l : u≤n) :
    f^[n+p]=f^[n] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show u+k+p=(u+p)+k by omega,Function.iterate_add,Function.iterate_add f u k,a.back]

theorem Repeats.later (a : Repeats f u p) {n} (l : u≤n) (k : ℕ) :
    f^[n+p*k]=f^[n] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,a.next (n:=n+p*k) (by omega),ih]

theorem Repeats.equal (a : Repeats f u p) {s t r : ℕ}
    (l : s+u≤t) (v : s+u≤r) (eq : t%p=r%p) : f^[t-s]=f^[r-s] := by
  have e : t-s+p*(r/p)=r-s+p*(t/p) := by
    have := Nat.mod_add_div t p
    have := Nat.mod_add_div r p
    omega
  exact (a.later (n:=t-s) (by omega) (r/p)).symm.trans
    ((congrArg (fun n => f^[n]) e).trans (a.later (n:=r-s) (by omega) (t/p)))

def phase (u p s r : ℕ) := p*(s+u)+r-s

theorem Repeats.lookup (a : Repeats f u p) {s t : ℕ} (l : s+u≤t) :
    f^[t-s]=f^[phase u p s (t%p)] := by
  have h := Nat.le_mul_of_pos_left (s+u) a.pos
  exact a.equal l (h.trans (Nat.le_add_right _ (t%p))) (by simp)

theorem Repeats.decode (a : Repeats f u p) {s t : ℕ} (l : s≤t) (q z : X) :
    ((∀ i∈List.range u, t=s+i → z=f^[i] q) ∧
      (s+u≤t → ∀ i∈List.range p, t%p=i → z=f^[phase u p s i] q)) ↔
    z=f^[t-s] q := by
  constructor
  · rintro ⟨b,h⟩
    by_cases d : s+u≤t
    · rw [a.lookup d]
      exact h d _ (List.mem_range.mpr (Nat.mod_lt _ a.pos)) rfl
    exact b (t-s) (List.mem_range.mpr (by omega)) (by omega)
  rintro rfl
  constructor
  · intro i _ h
    rw [h,Nat.add_sub_cancel_left]
  intro d i _ h
  rw [a.lookup d,h]

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.eventual
#print axioms CoastlineQ.Own.Motion.Repeats.decode
