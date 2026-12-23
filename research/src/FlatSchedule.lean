import FlatAlphabet

/-! The three queried positions may be arbitrary or repeated. Forgetting an unobserved sign is never used as a permission to inspect the source inside the answering procedure. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Family Four Obs four marks hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {p q : Key} {s : Sample} {D : Tray} {U : Window} {x' y' z' : Kind}
def schedule : Kind → Kind → Kind → Tray
  | .inl i,.inl j,.inl k => ordinary i j k
  | .inl i,.inl j,.inr p => solo i j p
  | .inl i,.inr p,.inl j => solo i j p
  | .inr p,.inl i,.inl j => solo i j p
  | .inl i,.inr p,.inr q => duo i p q
  | .inr p,.inl i,.inr q => duo i p q
  | .inr p,.inr q,.inl i => duo i p q
  | .inr p,.inr q,.inr r => trio p q r
theorem symmetric (v : tally D x' y') : tally D y' x' := by
  have a (x y) : answer x y=answer y x := by cases x <;> cases y <;> simp [answer,eq_comm]
  have b (x y) : score D x y=score D y x := by simp only [score,Bool.and_comm]
  rw [tally,a,b];exact v
theorem switchA (v : covers D x' y' z') : covers D y' x' z' := by
  obtain ⟨a,b,c,d,e,f⟩ := v
  exact ⟨b,a,c,symmetric d,f,e⟩
theorem switchB (v : covers D x' y' z') : covers D x' z' y' := by
  obtain ⟨a,b,c,d,e,f⟩ := v
  exact ⟨a,c,b,e,d,symmetric f⟩
theorem complete (x y z : Kind) : covers (schedule x y z) x y z := by
  cases x with
  | inl =>
    cases y with
    | inl => cases z
             · exact abc ..
             exact abg ..
    | inr => cases z
             · exact switchB (abg ..)
             exact agg ..
  | inr =>
    cases y with
    | inl => cases z
             · exact switchA (switchB (abg ..))
             exact switchA (agg ..)
    | inr => cases z
             · exact switchB (switchA (agg ..))
             exact ggg ..

def sign (z : W) (j : ℕ) := (Fourth.letter z j 0).sign
def label (z : W) (p : Key) (j : ℕ) : Key := (p.1,p.2.1,sign z j)
def red (p : Key) := p.2.2 = inner p
instance code_dec (p : Key) : Decidable (red p) := by unfold red;infer_instance
def kind (z : W) (i : ℕ) : Kind :=
  if h : i<3 then main ⟨i,by omega⟩ else if part i=0 then main 3
  else mark (label z (home i) (row i))
def showBit (i : ℕ) := i<3 ∨ part i=0 ∨ part i=1 ∨ (part i=2 ∧ red (home i))
instance use_dec (i : ℕ) : Decidable (showBit i) := by unfold showBit;infer_instance
def chart (z : W) (s : Sample) (i : ℕ) := if showBit i then bit s (kind z i) else false
def scheme (z : W) (U : Window) := schedule (kind z U.1) (kind z U.2.1) (kind z U.2.2)
def table (z : W) : Quartet.Family := fun w i => chart z (scheme z w i)

theorem allowed (z : W) (h : i∈Quartet.marks U) : legal (scheme z U) (kind z i) := by
  obtain ⟨a,b,c,_⟩ := complete (kind z U.1) (kind z U.2.1) (kind z U.2.2)
  rcases (Quartet.in_table _).mp h with rfl|rfl|rfl
  · exact a
  · exact b
  exact c
theorem pair (z : W) (h : i∈Quartet.marks U) (k : j∈Quartet.marks U) :
    tally (scheme z U) (kind z i) (kind z j) := by
  obtain ⟨a,b,c,d,g,f⟩ := complete (kind z U.1) (kind z U.2.1) (kind z U.2.2)
  rcases (Quartet.in_table _).mp h with rfl|rfl|rfl <;>
    rcases (Quartet.in_table _).mp k with rfl|rfl|rfl
  · exact a.2
  · exact d
  · exact g
  · exact symmetric d
  · exact b.2
  · exact f
  · exact symmetric g
  · exact symmetric f
  exact c.2

end
end KnotRoundTrip.Next.AnyTicket.Flat
