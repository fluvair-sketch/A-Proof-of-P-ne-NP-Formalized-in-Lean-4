import OwnMacro

/-! Track the physical GATHER state one step at a time. The head
flag can survive a marked triple up to and including the first cell
of the next triple. In particular a zero flag at every triple
boundary is not assumed. -/
namespace CoastlineQ.Own.Gather
open Complexity Complexity.TM Complexity.NTM.SingleTape
open Macro
open scoped Classical
noncomputable section

variable {k M i : ℕ} {N : NTM k} {z : Physical N} {w : Fin k → Tape}

theorem plus (N : NTM k) (z : Physical N) (a b : ℕ) :
    atStep N z (a+b) = atStep N (atStep N z a) b := by
  exact (NTM.singleTapeSim N).trace_add_fun a b (fun _ => false) z

theorem end_cell (k M : ℕ) : blockStart k (M+1) = 1 + 3*k*M := by
  simp only [blockStart, blockWidth, Nat.add_sub_cancel]
  rw [Nat.mul_comm M (3*k)]

/-- Local sweep time i is absolute macro time 1+i. It is also
the physical cell index, since RUN places the work head at 1. -/
def mark (w : Fin k → Tape) (j : Fin k) := headBitCell k (w j).head j

def marks (w : Fin k → Tape) :=
  (Finset.univ : Finset (Fin k × Fin 4)).image (fun t => mark w t.1 + t.2.val)

theorem marks_card (w : Fin k → Tape) : (marks w).card ≤ 4*k := by
  apply le_trans Finset.card_image_le
  simp [Nat.mul_comm]

theorem marked (w : Fin k → Tape) (j : Fin k) {d : ℕ} (hd : d < 4) :
    mark w j + d ∈ marks w :=
  Finset.mem_image.mpr ⟨(j, ⟨d,hd⟩),Finset.mem_univ _,rfl⟩

private theorem located {t : Tape} (hk : 1 ≤ k) (inv : SimInvAt k t w M)
    (lt : i < 3*k*M) (slot : i%3 = 0) (one : t.cells (1+i) = Γ.one) :
    ∃ j, 1+i = mark w j := by
  have small : i/3 < k*M := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact lt)
  obtain ⟨b,j,hb,hj,place⟩ : ∃ b j, b < M ∧ j < k ∧ k*b+j = i/3 :=
    ⟨i/3/k, i/3%k, Nat.div_lt_of_lt_mul small, Nat.mod_lt _ hk, Nat.div_add_mod _ _⟩
  let r : Fin k := ⟨j,hj⟩
  have addr : 1+i = headBitCell k (b+1) r := by
    simp only [headBitCell, blockStart, blockWidth, Nat.add_sub_cancel, r]
    rw [Nat.mul_comm b (3*k), Nat.mul_assoc]
    omega
  rw [addr, inv.headBit _ (Nat.succ_pos b) hb r] at one
  split at one
  · next h => exact ⟨r, by rw [mark, h]; exact addr⟩
  contradiction

def age (slot : Fin 3) : ℕ := if slot = 0 then 3 else slot.val

def Tracks (w : Fin k → Tape) (i : ℕ) (p : SweepPos k) (rf : Bool) :=
  p.2.val = i % 3 ∧ (rf = true → ∃ j, 1+i = mark w j + age p.2)

private theorem advance {p : SweepPos k} {rf : Bool} {s : Γ} (t : Tracks w i p rf)
    (found : p.2 = 0 → s = Γ.one → ∃ j, 1+i = mark w j) :
    Tracks w (i+1) (advanceSweep k p) (if p.2 = 0 then decide (s = Γ.one) else rf) := by
  rcases p with ⟨a,b⟩
  obtain ⟨pos,old⟩ := t
  fin_cases b
  · change 0 = i%3 at pos
    constructor
    · change 1 = (i+1)%3
      omega
    intro h
    obtain ⟨j,e⟩ := found rfl (of_decide_eq_true h)
    exact ⟨j,show 1+(i+1) = mark w j + 1 by omega⟩
  · change 1 = i%3 at pos
    constructor
    · change 2 = (i+1)%3
      omega
    intro h
    obtain ⟨j,e⟩ := old h
    change 1+i = mark w j + 1 at e
    exact ⟨j,show 1+(i+1) = mark w j + 2 by omega⟩
  change 2 = i%3 at pos
  constructor
  · change 0 = (i+1)%3
    omega
  intro h
  obtain ⟨j,e⟩ := old h
  change 1+i = mark w j + 2 at e
  exact ⟨j,show 1+(i+1) = mark w j + 3 by omega⟩

structure Scan (N : NTM k) (w : Fin k → Tape) (M i : ℕ) (z : Physical N) : Prop where
  state : ∃ q acc a b p rf pending,
    z.state = SimQ.gather (q,acc,a,b,p,rf,pending) ∧ Tracks w i p rf
  head : (z.work 0).head = 1+i
  inv : SimInvAt k (z.work 0) w M
  input : z.input.read ≠ Γ.start
  output : z.output.read ≠ Γ.start

theorem Scan.code (h : Scan N w M i z) (lt : i < 3*k*M) :
    (z.work 0).read ≠ Γ.blank ∧ (z.work 0).read ≠ Γ.start := by
  rw [Tape.read,h.head]
  have bound : 1+i < blockStart k (M+1) := by rw [end_cell]; omega
  exact ⟨h.inv.materialized_ne_blank (by omega) bound,h.inv.materialized_ne_start (by omega) bound⟩

theorem Scan.found (h : Scan N w M i z) (hk : 1 ≤ k) (lt : i < 3*k*M)
    {p : SweepPos k} {rf : Bool} (a : Tracks w i p rf)
    (pos : p.2 = 0) (one : (z.work 0).read = Γ.one) : ∃ j, 1+i = mark w j := by
  rw [Tape.read,h.head] at one
  exact located hk h.inv lt (by rw [← a.1,pos]; rfl) one

theorem Scan.step (h : Scan N w M i z) (hk : 1 ≤ k) (lt : i < 3*k*M) :
    Scan N w M (i+1) (atStep N z 1) := by
  obtain ⟨q,acc,a,b,p,rf,pending,st,track⟩ := h.state
  obtain ⟨hb,hs⟩ := h.code lt
  obtain ⟨_,e⟩ := gather_sweep_step1 N false _ z st hb hs h.input h.output
  unfold atStep
  refine ⟨?_,?_,h.inv.cells_congr (by rw [e]),by rw [e]; exact h.input,
    by rw [e]; exact h.output⟩
  · have tr := advance track (h.found hk lt track)
    rw [gather_trace1 N _ false z st]
    by_cases first : p.2 = 0
    · rw [ite_eq_left first] at tr
      simp only [gatherStep,hb,first,↓reduceIte]
      exact ⟨_,_,_,_,_,_,_,rfl,tr⟩
    rw [ite_eq_right first] at tr
    by_cases second : p.2 = 1 <;>
      simp only [gatherStep,hb,first,second,↓reduceIte] <;> exact ⟨_,_,_,_,_,_,_,rfl,tr⟩
  rw [e]
  change (z.work 0).head+1 = 1+(i+1)
  rw [h.head]
  omega

theorem Scan.calm (h : Scan N w M i z) (hk : 1 ≤ k) (lt : i < 3*k*M)
    (outside : 1+i ∉ marks w) : Motion.calm (Predict.predictor N) z := by
  obtain ⟨q,acc,a,b,p,rf,pending,st,track⟩ := h.state
  obtain ⟨hb,hs⟩ := h.code lt
  have code : (z.work 0).read = Γ.zero ∨ (z.work 0).read = Γ.one := by
    cases e : (z.work 0).read <;> first
      | exact .inl rfl
      | exact .inr rfl
      | exact False.elim (hb e)
      | exact False.elim (hs e)
  unfold Motion.calm
  rw [st]
  refine Predict.gather N h.input code h.output ?_ ?_
  · intro pos one
    obtain ⟨j,e⟩ := h.found hk lt track pos one
    exact outside (e.symm ▸ marked w j (d := 0) (by decide))
  cases e : rf with
  | false => rfl
  | true =>
    obtain ⟨j,t⟩ := track.2 e
    have l : age p.2 < 4 := by unfold age; split <;> omega
    exact False.elim (outside (t.symm ▸ marked w j l))

end
end CoastlineQ.Own.Gather
#print axioms CoastlineQ.Own.Gather.Scan.step
#print axioms CoastlineQ.Own.Gather.Scan.calm
