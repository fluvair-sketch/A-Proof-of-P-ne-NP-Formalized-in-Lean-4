import OwnAuthorTableSlots

/-! A fresh ONE at the verdict high cell cannot be a head marker,
a copied bit, a newly materialized blank, or a sweep-2 deposit. -/
namespace CoastlineQ.Own.Author
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (moveIndex)
noncomputable section

theorem back {w : Γ} (old : w≠Γ.one) : (readBackWrite w).toΓ ≠ Γ.one := by
  cases w <;> first | decide | exact (old rfl).elim

private theorem high_code (v : Γw) :
    (encSymW v).1.toΓ = Γ.one → v=Γw.one := by
  cases v <;> decide

variable {j : ℕ} (N : NTM (j+1)) (q : N.Q) (g : Γw × Dir3) (d : Dir3)
  (a b : Γ) (s : SweepPos (j+1)) (lm lc : Fin (j+1) → Bool)
  (f : Fin (j+1) → Γw × Dir3) (flag mat : Bool)
  (p : ℕ) (i w o : Γ)

private theorem scatter_right (carry : recorded N q f) (pos : aligned j s (p%block j))
    (mark : w=Γ.start ↔ p=0) :
    let e := scatter1Step (q,f,g,d,a,b,s,lc,lm,flag,mat) i w o
    stage N (moveIndex p (e.2.2.2.2.1 0)%block j) e.1 := by
  have right := advance pos
  by_cases blank : w=Γ.blank
  · by_cases wrap : mat=true ∧ s=(0,0)
    · have nz : 0<p := by
        by_contra! bad
        have start := mark.mpr (by omega)
        exact (by decide : Γ.blank≠Γ.start) (blank.symm.trans start)
      have hit := And.intro blank wrap
      have zero : aligned j (0,0) (p%block j) := wrap.2 ▸ pos
      simp only [scatter1Step,ite_eq_left blank,ite_eq_left wrap,ite_eq_left hit]
      exact turn zero nz
    have no : ¬(w=Γ.blank ∧ mat=true ∧ s=(0,0)) := fun h => wrap h.2
    simp only [scatter1Step,ite_eq_left blank,ite_eq_right wrap,ite_eq_right no]
    exact ⟨carry,right⟩
  have no : ¬(w=Γ.blank ∧ mat=true ∧ s=(0,0)) := fun h => blank h.1
  simp only [scatter1Step,ite_eq_right blank,ite_eq_right no]
  (repeat' split) <;> exact ⟨carry,right⟩

private theorem scatter_left (pos : aligned j s (p%block j)) (mark : w=Γ.start ↔ p=0) :
    let e := scatter2Step (q,g,d,a,b,s,lm,lc) i w o
    stage N (moveIndex p (e.2.2.2.2.1 0)%block j) e.1 := by
  by_cases zero : w=Γ.start
  · simp only [scatter2Step,ite_eq_left zero]
    trivial
  have nz : 0<p := Nat.pos_of_ne_zero (mt mark.mpr zero)
  have left := retreat pos nz
  simp only [scatter2Step,ite_eq_right zero]
  (repeat' split) <;> exact left

private theorem high_write :
    (scatter1Step (q,f,g,d,a,b,highSlot j,lc,lm,flag,mat) i w o).2.1 0 =
      if w=Γ.blank then Γw.zero else
        if flag then (encSymW (f (Fin.last j)).1).1 else readBackWrite w := by
  by_cases blank : w=Γ.blank <;> simp [scatter1Step,highSlot,blank,Fin.last]

theorem forward (carry : recorded N q f) (pos : aligned j s (p%block j))
    (mark : w=Γ.start ↔ p=0) :
    let e := scatter1Step (q,f,g,d,a,b,s,lc,lm,flag,mat) i w o
    stage N (moveIndex p (e.2.2.2.2.1 0)%block j) e.1 ∧
      (p=verdictAddr j → w≠Γ.one → (e.2.1 0).toΓ=Γ.one →
        source N (SimQ.scatter1 (q,f,g,d,a,b,s,lc,lm,flag,mat))) := by
  refine ⟨scatter_right N q g d a b s lm lc f flag mat p i w o carry pos mark,?_⟩
  intro place old hit
  subst p
  obtain rfl := atHigh pos
  rw [high_write] at hit
  split at hit
  · contradiction
  split at hit
  · rename_i on
    have one := high_code _ hit
    have stop := carry one
    exact ⟨f,g,d,a,b,lc,lm,mat,by rw [on,stop],one⟩
  exact (back old hit).elim

theorem backward (pos : aligned j s (p%block j)) (mark : w=Γ.start ↔ p=0) :
    let e := scatter2Step (q,g,d,a,b,s,lm,lc) i w o
    stage N (moveIndex p (e.2.2.2.2.1 0)%block j) e.1 ∧
      (p=verdictAddr j → w≠Γ.one → (e.2.1 0).toΓ=Γ.one →
        source N (SimQ.scatter2 (q,g,d,a,b,s,lm,lc))) := by
  refine ⟨scatter_left N q g d a b s lm lc p i w o pos mark,?_⟩
  intro place old hit
  subst p
  obtain rfl := atHigh pos
  have notStart : w≠Γ.start := fun eq => by
    have h := mark.mp eq
    unfold verdictAddr at h
    omega
  simp only [scatter2Step,ite_eq_right notStart,ite_eq_right
    (show (highSlot j).2≠0 from by exact (by decide : (1:Fin 3)≠0))] at hit
  exact (back old hit).elim

end
end CoastlineQ.Own.Author
#print axioms CoastlineQ.Own.Author.forward
#print axioms CoastlineQ.Own.Author.backward
