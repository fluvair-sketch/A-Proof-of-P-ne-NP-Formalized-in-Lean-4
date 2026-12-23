import AnyMobile

/-! A packet of four equally weighted assignments to a local window. Three control labels and eight private labels suffice regardless of the source length. Non-first wires and data bits are read as zero. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Label := Fin 3 ⊕ Key
abbrev Roll := Key × Option Key
abbrev Deck := Fin 4 → Roll
abbrev ctrl (i : Fin 3) : Label := .inl i
abbrev lamp (q : Key) : Label := .inr q
def output (s : Roll) (q : Key) := decide (same2 s.1 q ∨ s.2=some q)
def validRow (s : Roll) := ∀ q, s.2=some q → s.1.2.2≠q.2.2
def vacant (s : Roll) : Label → Prop
  | .inl _ => True
  | .inr q => s.1≠q
def signal (s : Roll) : Label → Bool
  | .inl i => head s.1 i.val
  | .inr q => output s q
def code (i : ℕ) : Label := if h : i<3 then ctrl ⟨i,h⟩ else lamp (home i)
def shows (i : ℕ) := i<3 ∨ part i=1
instance shown (i : ℕ) : Decidable (shows i) := by unfold shows;infer_instance
def read (s : Roll) (i : ℕ) := if shows i then signal s (code i) else false
def good (s : Roll) (l : Label) := validRow s ∧ vacant s l

theorem selector (s : Roll) : key (read s)=s.1 := by
  unfold read
  simp only [key,shows,code]
  rfl
theorem address (s : Roll) (q : Key) (l : i<4) :
    read s (cell q j i)=if i=1 then output s q else false := by
  obtain ⟨a,b,_,d⟩ := at_cell q j l
  simp only [read,shows,code,not_lt.mpr a,dite_false,false_or,d,b,lamp,signal]
theorem regular (s : Roll) (v : validRow s) (z : W) :
    partialOK z s.1 (read s) := by
  refine ⟨selector _,fun q u j _ => ?_⟩
  have g : output s q=true → s.1.2.2=q.2.2 → False := by
    intro e t
    rcases of_decide_eq_true e with a|a
    · exact u (Prod.ext a.1 (Prod.ext a.2 t)).symm
    exact v q a t
  have f : same2 s.1 q → output s q=true := fun b => decide_eq_true (Or.inl b)
  simp only [valid,gate,selector,address _ _ (show 1<4 by decide),
    address _ _ (show 2<4 by decide),address _ _ (show 3<4 by decide)]
  norm_num
  tauto

theorem realization (S : Finset ℕ) {s : Roll} (v : validRow s)
    (u : ∀ i∈S, vacant s (code i)) (z : W) : history z S (read s) := by
  refine ⟨s.1,regular s v z,fun i h l => ?_⟩
  have d := u i h
  rw [code,dif_neg (not_lt.mpr l)] at d
  exact Ne.symm (show s.1≠home i from d)

def ticks (f : Fin 4 → Bool) := (f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat
def count (D : Deck) (x y : Label) := ticks (fun i => signal (D i) x && signal (D i) y)
def which (q : Key) : Key := (q.1,q.2.1,!q.2.2)
def score : Label → Label → ℕ
  | .inl i,.inl j => if i=j then 2 else 1
  | .inr p,.inr q => if p=q then 1 else 0
  | .inl i,.inr p | .inr p,.inl i => (head (which p) i.val).toNat
theorem score_symm (x y : Label) : score x y=score y x := by
  cases x <;> cases y <;> simp [score,eq_comm]
theorem count_symm (D : Deck) (x y : Label) : count D x y=count D y x := by
  simp only [count,Bool.and_comm]
def ready (D : Deck) (x : Label) :=
  (∀ i, good (D i) x) ∧ count D x x=score x x
def agree (D : Deck) (x y : Label) := count D x y=score x y
def covers (D : Deck) (x y z : Label) :=
  ready D x ∧ ready D y ∧ ready D z ∧ agree D x y ∧ agree D x z ∧ agree D y z
def four {α : Type} (a b c d : α) (i : Fin 4) : α :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

end
end KnotRoundTrip.Next.AnyTicket.Quartet
