import QuantSide

/-! Canonicalize the two old target slots. No new reads are assumed.
With OUT[1] as slot 0 and the work head as slot 1, the second slot
is an alias of the first compulsory read. At most three distinct
ordered pairs remain; at an actual write of OUT[1] only two remain. -/
namespace CoastlineQ.Quant.Tickets
open Complexity
open KnotRoundTrip.Next.Coast.Native
open NativeJoin (Loc Old prior)
open scoped Classical
noncomputable section
variable {Q : Type} {t : ℕ} {m : Meta Q} {A : BoolInv 2 Q} {a : Loc} {v : Old}

abbrev Slot := Fin 2 ⊕ Bool
def two {β : Type} (x y : β) (i : Fin 2) := if i=0 then x else y
def pairOK (A : BoolInv 2 Q) (t : ℕ) (m : Meta Q) (x y : Writable) (b c : Γ) :=
  A t m (two x y) (two b c)=true

theorem take (old : prior A t m a v=true)
    (i j : Slot) (order : rowIndex i<rowIndex j)
    (ne : extendAddr m a i≠extendAddr m a j) :
    pairOK A t m (extendAddr m a i) (extendAddr m a j) (v i) (v j) := by
  have rank : StrictMono (fun k => rowIndex (two i j k)) := by
    intro k l e
    fin_cases k <;> fin_cases l <;> first | exact order | exact False.elim (by revert e;decide)
  have fresh : Function.Injective (fun k => extendAddr m a (two i j k)) := by
    intro k l e
    fin_cases k <;> fin_cases l
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    · rfl
  have p := NativeJoin.prior_at old _ rank fresh
  have comm {β : Type} (f : Slot → β) :
      (fun k => f (two i j k))=two (f i) (f j) := by
    funext k;fin_cases k <;> rfl
  rw [comm,comm] at p
  exact p

theorem build
    (condition : ∀ i j : Slot, rowIndex i<rowIndex j →
      extendAddr m a i≠extendAddr m a j →
      pairOK A t m (extendAddr m a i) (extendAddr m a j) (v i) (v j)) :
    prior A t m a v=true := by
  rw [prior,testAllKeep_iff]
  intro O h
  let f := keepSelector O h
  have rank := keepSelector_mono O h
  dsimp only
  split
  · rename_i ok
    have ne : extendAddr m a (f 0)≠extendAddr m a (f 1) :=
      fun e => (by decide : (0:Fin 2)≠1) ((distinctB_correct _).mp ok e)
    have g := condition (f 0) (f 1) (rank (by decide : (0:Fin 2)<1)) ne
    have eq {β : Type} (p : Slot → β) :
        two (p (f 0)) (p (f 1))=(fun i => p (keepSelector O h i)) := by
      funext i;fin_cases i <;> rfl
    rw [pairOK,eq,eq] at g
    exact g
  · rfl

def target (h : ℕ) := two (Writable.out 1) (Writable.work h)
def symbols (x w o : Γ) : Old
  | .inl i => two x w i
  | .inr false => w
  | .inr true => o

theorem distinct (w : ℕ) : distinctB (target w)=true := by
  apply (distinctB_correct _).mpr
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem aliasing {x w o : Γ} (e : m.outHead=1 → x = o) :
    consistentB (extendAddr m (target m.workHead)) (symbols x w o)=true := by
  apply (consistentB_correct _ _).mpr
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [extendAddr,target,two,symbols] at h ⊢
  all_goals first | exact e h | exact e h.symm | exact (e h).symm

def required (A : BoolInv 2 Q) (t : ℕ) (m : Meta Q) (x w o : Γ) :=
  pairOK A t m (.out 1) (.work m.workHead) x w ∧
  pairOK A t m (.work m.workHead) (.out m.outHead) w o ∧
  (m.outHead≠1 → pairOK A t m (.out 1) (.out m.outHead) x o)

theorem extract (old : prior A t m a v=true) {i : Fin 2} (spot : a i=.out 1) :
    required A t m (v (.inl i)) (v (.inr false)) (v (.inr true)) := by
  have p : rowIndex (Sum.inl i)<rowIndex (Sum.inr false : Slot) := i.isLt
  have q : rowIndex (Sum.inl i)<rowIndex (Sum.inr true : Slot) := i.isLt.trans (by decide)
  refine ⟨?_,take old (.inr false) (.inr true) (by decide) (by simp [extendAddr]),?_⟩
  · simpa only [extendAddr,spot] using
      take old (.inl i) (.inr false) p (by simp [extendAddr,spot])
  · intro ne
    simpa only [extendAddr,spot] using
      take old (.inl i) (.inr true) q (by simp [extendAddr,spot,Ne.symm ne])

theorem enough {x w o : Γ} (h : required A t m x w o) :
    prior A t m (target m.workHead) (symbols x w o)=true := by
  apply build
  intro i j ord ne
  fin_cases i <;> fin_cases j <;>
    simp [rowIndex,extendAddr,target,two,symbols] at ord ne ⊢
  all_goals first | exact h.1 | exact h.2.1 | exact h.2.2 (Ne.symm ne)

theorem canonical (x w o : Γ) :
    prior A t m (target m.workHead) (symbols x w o)=true ↔ required A t m x w o :=
  ⟨fun h => extract h (i:=0) rfl,enough⟩
end
end CoastlineQ.Quant.Tickets
#print axioms CoastlineQ.Quant.Tickets.aliasing
#print axioms CoastlineQ.Quant.Tickets.canonical
