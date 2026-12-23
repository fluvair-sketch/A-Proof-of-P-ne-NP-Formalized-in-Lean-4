import FWParityLink

/-! All four *forward* addresses can be made off-diagonal and live.
    On one fixed public input the target has to react to the other
    word, if the ordinary output is right on the four reversed addresses. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open BarrierRoundTrip
open GateSelf OrthCore
open scoped Classical
noncomputable section
variable {p r j z : Bits} {A : List Bits} {g R : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ}

def liveRow (a : GateSelf.Vec m) (i : Fin 4) : Addr m :=
  (![(![0,0], ![0,1], a), (![0,0], ![1,1], a),
     (![0,1], ![0,0], a), (![0,1], ![1,0], a)] : Fin 4 → Addr m) i

def rightBit (i : Fin 4) : Bool := (![false,false,true,true] : Fin 4 → Bool) i

theorem off (a : GateSelf.Vec m) (i : Fin 4) :
    (liveRow a i).1≠(liveRow a i).2.1 ∧ (liveRow a i).1= ![0,Mask.bit (rightBit i)] := by
  constructor
  · intro e
    have h := congrFun e 1
    fin_cases i
    · exact (zero_ne_one : (0:F)≠1) h
    · exact (zero_ne_one : (0:F)≠1) h
    · exact (one_ne_zero : (1:F)≠0) h
    · exact (one_ne_zero : (1:F)≠0) h
  fin_cases i <;> rfl

private theorem low_sum (a : GateSelf.Vec m) (w : Wire (4+m)) :
    (∑ i : Fin 4, Wire.eval w (data (OrthCore.swap (liveRow a i))))=0 := by
  unfold Wire.eval
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←Finset.mul_sum]
  suffices h : (∑ i : Fin 4, push 1 (data (OrthCore.swap (liveRow a i))) j)=0 by
    rw [h,mul_zero]
  rw [Fin.sum_univ_four]
  cases j using Fin.cases with
  | zero => exact (by decide : (1:F)+1+1+1=0)
  | succ j =>
    simp only [push_succ,data]
    cases j using Fin.addCases with
    | left k =>
      simp only [Fin.append_left]
      fin_cases k <;> first
        | exact (by decide : (0:F)+1+0+1=0)
        | exact (by decide : (1:F)+1+0+0=0)
    | right k =>
      simp only [Fin.append_right]
      exact (by decide : ∀ x:F,x+x+x+x=0) (a k)

def reversed (C : Prog m) (f : Bool → Bool → Bool) :=
  ∀ i, let u := liveRow C.alpha i
    (label C).out (OrthCore.swap u)=asField f u.2.1

theorem forward_odd (C : Prog m) {f : Bool → Bool → Bool} (yes : ∀ x y, f x y=(x && y))
    (old : reversed C f) :
    (∑ i : Fin 4, (label C).target (liveRow C.alpha i))=1 := by
  have each (i) : (label C).target (liveRow C.alpha i) =
      OrthCore.base (liveRow C.alpha i).2.1 -
        Wire.eval C.low (data (OrthCore.swap (liveRow C.alpha i))) := by
    have e := old i
    change readout C.trace C.low C.alpha (OrthCore.swap (liveRow C.alpha i)) =
      asField f (liveRow C.alpha i).2.1 at e
    have eq : (liveRow C.alpha i).2.2=C.alpha := by fin_cases i <;> rfl
    have zero : OrthCore.base (liveRow C.alpha i).1=0 := by
      rw [(off _ _).2,OrthCore.base];exact zero_mul _
    rw [actualBase yes,readout] at e
    change orth C.trace _=_
    rw [orth,zero,zero_add,eq,←e,add_sub_cancel_left]
  simp only [each,Finset.sum_sub_distrib,low_sum,sub_zero]
  rw [Fin.sum_univ_four]
  exact (by decide : (0:F)*1+1*1+0*0+1*0=1)

theorem split_live (C : Prog m) {f : Bool → Bool → Bool} (yes : ∀ x y, f x y=(x && y))
    (old : reversed C f) :
    ∃ i j, rightBit i=rightBit j ∧
      (label C).target (liveRow C.alpha i)=1 ∧
      (label C).target (liveRow C.alpha j)=0 := by
  have par := forward_odd C yes old
  rw [Fin.sum_univ_four] at par
  let h := fun i => (label C).target (liveRow C.alpha i)
  have pair (i j) (same : rightBit i=rightBit j) (ne : h i≠h j) :
      ∃ a b, rightBit a=rightBit b ∧ h a=1 ∧ h b=0 := by
    rcases (by decide : ∀ x y:F, x≠y → (x=1 ∧ y=0) ∨ (y=1 ∧ x=0)) _ _ ne with p|p
    · exact ⟨i,j,same,p⟩
    exact ⟨j,i,same.symm,p⟩
  by_cases e : h 0=h 1
  · apply pair 2 3 rfl
    intro e'
    change h 0+h 1+h 2+h 3=1 at par
    rw [e,e'] at par
    exact (by decide : ∀ x y:F, x+x+y+y≠1) _ _ par
  exact pair 0 1 rfl e

theorem same_live_question (h : event R g gate p A r j z M U) (C : Prog m)
    (old : reversed C (signal R gate p A r j z)) :
    ∃ a b, rightBit a=rightBit b ∧
      (liveRow C.alpha a).1=(liveRow C.alpha b).1 ∧
      (label C).target (liveRow C.alpha a)=1 ∧
      (label C).target (liveRow C.alpha b)=0 ∧
      signal R gate p A r j z false (rightBit a)=false ∧
      (let u := query R p A r j z false (rightBit a)
       Stars.live (g u) (Endgame.root u)) := by
  obtain ⟨a,b,same,one,zero⟩ := split_live C h.1 old
  exact ⟨a,b,same,by rw [(off _ _).2,(off _ _).2,same],one,zero,
    (h.1 _ _).trans (Bool.false_and _),(h.2.2.2.1 _ _).mpr (Bool.false_and _)⟩

/-- For this test it is enough to transfer target ones on the four
    live forward addresses. There is no transfer requirement on a
    dead forward input or on a zero of the orthogonal target. -/
theorem positive_gap (C : Prog m) (built : ∀ u, Thread.Built u (g u))
    (red : Reduction R) (ok : ∀ u, Plain.sound u (g u) (gate u))
    (w : Window p A r j z) (stop : ¬joint p A r j)
    (old : reversed C (signal R gate p A r j z))
    (transfer : ∀ i, (label C).target (liveRow C.alpha i)=1 →
      signal R gate p A r j z false (rightBit i)=true) :
    ∃ x y, (x && y)=false ∧ signal R gate p A r j z x y=true ∧
      3≤cost R g gate p A r j z x y := by
  by_contra! none
  have act (x y : Bool) : signal R gate p A r j z x y=(x && y) := by
    let u := query R p A r j z x y
    have live : Stars.live (g u) (Endgame.root u) ↔ (x && y)=false :=
      (Plain.zero_live (built u)).trans ((red _ _ (w.wide x y)).trans
        ((w.truth x y).trans (or_iff_left stop)))
    cases bit : x && y
    · apply Bool.eq_false_iff.mpr
      intro hit
      exact (none x y bit hit).not_ge (Endgame.actual_price (built u) (live.mpr bit) hit)
    apply Bool.eq_true_of_not_eq_false
    intro yes
    exact Bool.false_ne_true ((live.mp (ok _ _ (Endgame.root_valid u) yes)).symm.trans bit)
  obtain ⟨i,_,_,one,_⟩ := split_live C act old
  exact Bool.false_ne_true ((Bool.false_and _).symm.trans
    ((act _ _).symm.trans (transfer i one)))

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.off
#print axioms FinalWeave.Parity.forward_odd
#print axioms FinalWeave.Parity.split_live
#print axioms FinalWeave.Parity.same_live_question
#print axioms FinalWeave.Parity.positive_gap
