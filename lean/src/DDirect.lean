import DAverage

/-! No compiler or gate on this input. The very same panel, with
one final positive unit, is a literal instance of ThreeSAT.language.
Accepting the NO cases makes the diagonal the accepting part. -/
namespace KnotRoundTrip.Next.Inside.Direct
open Complexity Complexity.SAT
open PNP.ClockBridge
open PNP.TriangleSimulation (symbolAt orbit)
open Tape (accepts west Mix)
open scoped Classical
noncomputable section

variable {k : ℕ}
def forced : CNF := [[Lit.pos 0,Lit.pos 0,Lit.pos 0]]
def word (u v : Data k) := CNF.encode (formula u v ++ forced)
def N (k : ℕ) := span k+14
def B (k : ℕ) := 32*k^4
def right (v : Data k) := (half v).encode ++ forced.encode
def atCut (k : ℕ) (i : Fin (B k)) : ℤ := ↑(ruler k + i.val)

theorem code (u v : Data k) :
    word u v=(left u).encode++((center k).encode++right v) := by
  simp only [word,formula,right,CNF.encode_append,List.append_assoc]

theorem ordinary (u v : Data k) : word u v∈ThreeSAT.language ↔ u≠v := by
  have p : CNF.Is3CNF (formula u v++forced) := by
    intro c m
    rcases List.mem_append.mp m with h|h
    · exact exact3 _ _ _ h
    rw [List.mem_singleton.mp h]
    rfl
  rw [word,ThreeSAT.encode_mem_language_iff,and_iff_right p,
    CNF.satisfiable_iff_functionSatisfiable_internal,← possible]
  apply exists_congr
  intro a
  have l : CNF.evalTotal a forced = a 0 := by
    simp [forced,CNF.evalTotal,Clause.evalTotal]
  rw [app,l,Bool.and_eq_true,and_comm]

theorem length (u v : Data k) : (word u v).length=N k := by
  rw [word,CNF.encode_append,List.length_append]
  exact congrArg (·+14) (dimension u v)

theorem bounds (k : ℕ) (p : 0<k) :
    B k ≤ N k ∧ N k≤1714*k^4 ∧ 0 < B k := by
  have l := (gap k).1
  have h := maximum k p
  have y : 0<k^4 := Nat.pow_pos p
  unfold B N
  unfold cuts at l
  unfold total at h
  unfold span at *
  omega

theorem once (k : ℕ) : Function.Injective (atCut k) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp h))

theorem left_len (u : Data k) : (left u).encode.length=ruler k := same _ _

theorem mix (M : OneHead) (u v : Data k) (i : Fin (B k)) :
    Mix M (atCut k i) true (M.start (word u u)) (M.start (word v v)) (M.start (word u v)) := by
  have l : west (atCut k i) 0=true := by simp [west,atCut];omega
  rw [code,code,code]
  refine ⟨l,l,rfl,rfl,?_,?_⟩
  · intro j h
    have p : ruler k+i.val ≤ ((left u).encode++(center k).encode).length := by
      have c := (gap k).1
      have b := i.isLt
      unfold B at b
      unfold cuts at c
      rw [List.length_append,left_len];omega
    have w := west_piece (a:=right u) (b:=right v) p h
    rw [List.append_assoc,List.append_assoc] at w
    exact ⟨w,congrArg M.seed w⟩
  intro j h
  have e : symbolAt ((left u).encode++((center k).encode++right v)) j =
      symbolAt ((left v).encode++((center k).encode++right v)) j :=
    Tape.right_piece (k:=ruler k+i.val) (by rw [left_len,left_len]) (by rw [left_len];omega) h
  exact ⟨e,congrArg M.seed e⟩

def solves (M : OneHead) :=
  ∀ x : W, ∃ r, M.result (orbit M.next r (M.start x)).control=some (decide (x∉ThreeSAT.language))
def runs (M : OneHead) (time : Data k → ℕ) :=
  ∀ u, accepts M (M.start (word u u)) (time u)
def record (M : OneHead) (time : Data k → ℕ) (j : Fin (B k)) (u : Data k) :=
  Tape.trail M (atCut k j) (time u) (M.start (word u u))

theorem schedule {M : OneHead} (h : solves M) (k : ℕ) :
    ∃ time : Data k → ℕ, runs M time := by
  have p (u : Data k) : ∃ r, accepts M (M.start (word u u)) r := by
    obtain ⟨r,g⟩ := h (word u u)
    rw [decide_eq_true (mt (ordinary u u).mp (fun ne => ne rfl))] at g
    exact ⟨r,g⟩
  exact Classical.axiomOfChoice p

theorem separates {M : OneHead} (h : solves M) {time : Data k → ℕ}
    (p : runs M time) (j : Fin (B k)) : Function.Injective (record M time j) := by
  intro u v same
  obtain ⟨n,f⟩ := Tape.splice (mix M u v j) (p u) (p v) same
  obtain ⟨r,g⟩ := h (word u v)
  have a := of_decide_eq_true (Tape.consistent g f)
  exact not_not.mp (mt (ordinary u v).mpr a)

end
end KnotRoundTrip.Next.Inside.Direct
