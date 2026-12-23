import MixedData
import SafeDepth
import MaskedCone
import BoardEnd

/-!
Preserve the original root and the actual encoding of the whole board.
The single prefix query appends raw bits. The public board uses eight
doubled words. Counting records from the right gives the two possible
positions of every changed bit with no dependence on its row label.
-/
namespace BarrierRoundTrip.Mixed
open Complexity LivePairs FixedTests
open Weave.OddCube (Corner origin add)
open SecondExchange (Panel Slot Square wire obs code e)
open PNP.TriangleSimulation (signature)

variable {q : Query} {v d : ℕ} {a : Corner → W}

private theorem parity {r L : ℕ} (h : r=L ∨ r=L^2) : r%2 = L%2 := by
  rcases h with rfl|rfl
  · rfl
  rw [Nat.pow_two,Nat.mul_mod]
  rcases (show L%2=0 ∨ L%2=1 by omega) with f|f <;> rw [f]

private theorem after_root {x p u : W} {j : ℕ}
    (ne : (pair x p)[j]? ≠ (pair x u)[j]?) :
    ∃ k, j = (delimit x).length + k ∧ p[k]? ≠ u[k]? := by
  rw [pair,pair] at ne
  by_cases early : j < (delimit x).length
  · rw [List.getElem?_append_left early,List.getElem?_append_left early] at ne
    exact (ne rfl).elim
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at ne
    exact ⟨j-(delimit x).length,by omega,ne⟩

/-- The site of a changed raw bit has opposite parity from both radii. -/
private theorem single (h : Family q v d a) (par : d%2=v%2) (i j : Corner) :
    view 2 (q.1,a i) = view 2 (q.1,a j) := by
  have len : (pair q.1 (a i)).length = (pair q.1 (a j)).length := by
    rw [pair_length,pair_length,h.length,h.length]
  apply MaskedCone.same _ _ _ len
  intro t _ ne r radii s atSite
  obtain ⟨k,offset,diff⟩ := after_root ne
  rw [delimit_length] at offset
  have same := h.positions i j k diff
  have rem := parity radii
  rw [pair_length,h.length] at rem
  omega

/-- A difference of delimiters occurs at one of the two copies of a
changed bit. The terminal pair [false,true] is the same on both sides. -/
private theorem doubled_change {p u : W} {j : ℕ} (len : p.length=u.length)
    (diff : (delimit p)[j]? ≠ (delimit u)[j]?) :
    ∃ k, k < p.length ∧ p[k]? ≠ u[k]? ∧ (j=2*k ∨ j=2*k+1) := by
  induction p generalizing u j with
  | nil =>
    have empty : u=[] := List.length_eq_zero_iff.mp len.symm
    subst u; exact (diff rfl).elim
  | cons b p ih =>
    cases u with
    | nil => simp at len
    | cons c u =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [delimit_cons,delimit_cons] at diff
      cases j with
      | zero => exact ⟨0, Nat.zero_lt_succ _, by simpa using diff, Or.inl rfl⟩
      | succ j =>
        cases j with
        | zero => exact ⟨0, Nat.zero_lt_succ _, by simpa using diff, Or.inr rfl⟩
        | succ j =>
          obtain ⟨k,le,ne,atK⟩ := ih (j:=j) len (by simpa using diff)
          exact ⟨k+1,Nat.succ_lt_succ le,by simpa using ne,by omega⟩

private theorem size (h : Family q v d a) (m : ℕ) (u : Fin m → Corner) :
    (code m (fun i => a (u i))).length = 2*(m*(d+1)) := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h.length,ih (fun i => u i.succ),Nat.succ_mul m (d+1)]
    omega

private theorem locate (h : Family q v d a) (m : ℕ) (u w : Fin m → Corner)
    (j : ℕ) (diff : (code m (fun i => a (u i)))[j]? ≠
                    (code m (fun i => a (w i)))[j]?) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ ∃ k : ℕ, k < d ∧ k%2048 = v%2048 ∧
      (j + 2*(t*(d+1)) = 2*(m*(d+1)) + 2*k ∨
       j + 2*(t*(d+1)) = 2*(m*(d+1)) + 2*k + 1) := by
  induction m generalizing j with
  | zero => exact (diff rfl).elim
  | succ m ih =>
    rw [code,code,pair,pair] at diff
    have left : (delimit (a (u 0))).length = 2*d+2 := by rw [delimit_length,h.length]
    have right : (delimit (a (w 0))).length = 2*d+2 := by rw [delimit_length,h.length]
    by_cases early : j < 2*d+2
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at diff
      obtain ⟨k,inK,ne,pos⟩ := doubled_change
        ((h.length (u 0)).trans (h.length (w 0)).symm) diff
      rw [h.length] at inK
      exact ⟨m+1,by omega,le_rfl,k,inK,h.positions _ _ _ ne,by omega⟩
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
          left,right] at diff
      obtain ⟨t,lo,hi,k,inK,cls,pos⟩ := ih (fun i => u i.succ) (fun i => w i.succ)
        (j-(2*d+2)) diff
      refine ⟨t,lo,by omega,k,inK,cls,?_⟩
      rw [Nat.succ_mul m (d+1)]
      omega

private theorem all_slots (h : Family q v d a)
    (safe : SafeDepth (2*q.1.length+q.2.length+12) v d) (u w : Fin 8 → Corner) :
    signature 2 (pair (packed q) (code 8 (fun i => a (u i)))) =
      signature 2 (pair (packed q) (code 8 (fun i => a (w i)))) := by
  have radius (p : Fin 8 → Corner) :
      (pair (packed q) (code 8 (fun i => a (p i)))).length + 2 =
      2*((2*q.1.length+q.2.length+12)+8*d) := by
    rw [pair_length,packed,pair_length,size h]
    omega
  apply MaskedCone.same _ _ _ (Nat.add_right_cancel ((radius u).trans (radius w).symm))
  intro j _ ne r radii s atSite
  obtain ⟨l,offset,diff⟩ := after_root ne
  rw [delimit_length,packed,pair_length] at offset
  obtain ⟨t,lo,hi,k,inK,cls,pos⟩ := locate h 8 u w l diff
  rw [radius u] at radii
  have even := parity radii
  exact safe.2 t lo hi k inK cls r radii s (by omega)

/-- The same legal family gives the full 8 by 8 square on the unaltered
formula. Both the root-aware wire and every same-column comparison use
the complete level-two inventory. -/
theorem board_of_depth (h : Family q v d a)
    (safe : SafeDepth (2*q.1.length + q.2.length + 12) v d) :
    ∃ A : SecondExchange.Panel 7, SecondExchange.Square 2 q A := by
  let A : Panel 7 := fun i j => a (add (e.symm i) (e.symm j))
  let g : Slot 7 → Fin 8 → Corner :=
    fun i t => add (e.symm i) (e.symm (Fin.cases none some t))
  have capped : d ≤ q.1.length+1 := by
    obtain ⟨w,hw,pre⟩ := (h.verdict origin).mpr rfl
    have le := pre.length_le.trans (SAT.ThreeSAT.witness_length_le _ _ hw)
    rwa [h.length] at le
  have recode (i : Slot 7) :
      wire (packed q) (A i) = pair (packed q) (code 8 (fun t => a (g i t))) := by
    conv_rhs => rw [code]
    simp only [wire,A,g,Fin.cases_zero,Fin.cases_succ]
  refine ⟨A,?_,?_,?_,fun _ _ _ => single h safe.1 _ _⟩
  · intro i
    refine ⟨⟨d,capped,fun j => ⟨h.extendsRoot _,h.length _⟩⟩,?_⟩
    intro j
    have eq : ∀ u w : Corner, add u w = origin ↔ w=u := by decide
    exact (h.verdict _).trans ((eq (e.symm i) (e.symm j)).trans e.symm.injective.eq_iff)
  · intro i j
    unfold obs
    rw [recode,recode]
    exact all_slots h safe (g i) (g j)
  · intro i j t equal
    have eq := congrArg (add (e.symm i)) (h.distinct equal)
    rw [Weave.OddCube.add_left_cancel,Weave.OddCube.add_left_cancel] at eq
    exact e.symm.injective eq

end BarrierRoundTrip.Mixed

#print axioms BarrierRoundTrip.Mixed.board_of_depth
