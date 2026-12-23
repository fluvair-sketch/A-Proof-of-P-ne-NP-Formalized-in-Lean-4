import ThirdControl
import ThirdRejoin

/-! A sufficient condition AFTER acquiring the extra information.
The machine may visit every cell, perform arbitrary computation and
return at different times on the two boards. If the two writable
configurations coincide and the remaining time is too short for a
fresh differing read, the original code passes all original rows. -/
namespace CoastlineQ.Cross
open Complexity Elevator Elevator.Third
open scoped Classical
noncomputable section
variable {n i u v r : ℕ} {M : TM n} {bad : Language} {q : Polynomial ℕ} {f : Bits → Bits}
variable {dom body : Language} {width : Bits → ℕ} {p c : Bits} {z : SAT.CNF}

def pairCorrect (M : TM n) (z : SAT.CNF) :=
  Verdict M (Tail.base z) (decide (Tail.base z∈Circuit.closed)) ∧
    Verdict M (Wide.word z 5) true

theorem pair_of_global (ok : History.Correct M Circuit.closed) (z : SAT.CNF) :
    pairCorrect M z :=
  ⟨Tail.outcome ok decide_eq_true_iff.symm,Tail.outcome ok (iff_of_true (Wide.positive z).2 rfl)⟩

theorem new_read (h : CorrectReduction bad q f) (fail : ¬Pass bad q p c)
    (ok : pairCorrect M (panel f p c))
    (hit : Wide.event M (panel f p c) i) (left : i<u)
    (same : Rejoin.equal M (board f p c) (Wide.word (panel f p c) 5) u v)
    (done : M.halted (run M (board f p c) (u+r))) :
    let x := board f p c
    let z := panel f p c
    let d := Wide.port z
    (∃ k<r, Rejoin.newRead M x (Wide.word z 5) u v d k) ∧
      d<pos M x u+r ∧ i+2*(d-pos M x u)<u+r := by
  intro x z d
  have no := Tail.closed_no ((h p c).mpr fail)
  have diff : decide (Tail.base z∈Circuit.closed)≠true :=
    fun e => no (decide_eq_true_iff.mp e)
  obtain ⟨t,l⟩ := Rejoin.required (Wide.other_length z) (Wide.edge z).1 same ok.1 ok.2 diff done
  exact ⟨t,l,Rejoin.excursion hit.1 left.le (Wide.other_length z) (Wide.edge z).1
    same ok.1 ok.2 diff done⟩

/-- A timed return can be specified entirely by the two actual runs,
without knowing which rows pass. Equality includes control, head,
all work tapes and the output tape. It excludes the original input.
The two clocks i and u are on the first run, v on the second. -/
def timely (M : TM n) (z : SAT.CNF) :=
  let x := Tail.base z
  let y := Wide.word z 5
  let d := Wide.port z
  ∃ i u v r : ℕ, Wide.event M z i ∧ arrival M y d i ∧ i<u ∧ i<v ∧
    Rejoin.equal M x y u v ∧ M.halted (run M x (u+r)) ∧
      (pos M x u+r≤d ∨ u+r ≤ i+2*(d-pos M x u))

theorem passes (h : CorrectReduction bad q f)
    (ok : pairCorrect M (panel f p c)) (returned : timely M (panel f p c)) :
    Pass bad q p c := by
  obtain ⟨i,u,v,r,e,_,left,_,same,done,l⟩ := returned
  by_contra fail
  obtain ⟨_,more,back⟩ := new_read h fail ok e left same (r:=r) done
  exact l.elim (not_le.mpr more) (not_le.mpr back)

/-- Extract *the same* c, at the original cubic budget, with every
exact-width check. No local soundness or global validity of c is
supplied as a premise. -/
theorem extract (rules : Rows dom body width q) (h : CorrectReduction bodyᶜ q f)
    (short : c.length≤p.length^3)
    (ok : pairCorrect M (panel f p c)) (returned : timely M (panel f p c)) :
    p∈dom ∧ c.length≤p.length^3 ∧
      ∀ row : Bits, row.length=width p → pair (pair p c) row∈body := by
  obtain ⟨v,w⟩ := (row_iff rules p c).mp (passes h ok returned)
  exact ⟨v,short,w⟩

theorem source (rules : Rows dom body width q) (h : CorrectReduction bodyᶜ q f)
    (ok : History.Correct M Circuit.closed)
    (found : ∃ c : Bits, c.length≤p.length^3 ∧ timely M (panel f p c)) :
    Original dom width body p := by
  obtain ⟨c,short,e⟩ := found
  obtain ⟨v,l,checks⟩ := extract rules h short (pair_of_global ok _) e
  exact ⟨v,c,l,checks⟩

theorem packet_cost (rules : Rows dom body width q) (h : CorrectReduction bodyᶜ q f)
    (no : ¬Original dom width body p) (short : c.length≤p.length^3)
    (ok : History.Correct M Circuit.closed)
    (hit : Wide.event M (panel f p c) i) (left : i<u)
    (same : Rejoin.equal M (board f p c) (Wide.word (panel f p c) 5) u v)
    (done : M.halted (run M (board f p c) (u+r))) :
    let x := board f p c
    let z := panel f p c
    let d := Wide.port z
    (∃ k<r, Rejoin.newRead M x (Wide.word z 5) u v d k) ∧
      d<pos M x u+r ∧ i+2*(d-pos M x u)<u+r :=
  new_read h (fun s => no ((original rules _).mpr ⟨c,short,s⟩))
    (pair_of_global ok _) hit left same done

end
end CoastlineQ.Cross
#print axioms CoastlineQ.Cross.extract
#print axioms CoastlineQ.Cross.source
#print axioms CoastlineQ.Cross.packet_cost
