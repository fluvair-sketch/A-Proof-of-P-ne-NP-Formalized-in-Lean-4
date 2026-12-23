import ApexCount
import ApexSearch

/-! Unbounded examples with a single literal change. The P
board states precisely the job, even where the ordinary outside
answer, maximum threshold and all ten external addresses agree. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def unit0 : Clause := [.pos 0,.pos 0,.pos 0]
def other (b : Bool) : Clause := [.negVar 0,.negVar 0,⟨b,0⟩]
def source (n : ℕ) (b : Bool) : CNF := List.replicate (n+1) unit0 ++ [other b]
def input (n : ℕ) (b : Bool) := (source n b).encode
def sample (n : ℕ) (b : Bool) := Tandem.middle (input n b)
theorem real (n : ℕ) (b : Bool) : input n b∈SAT.language ↔ b=true := by
  change (source n b).encode∈CNFSAT.language ↔ _
  rw [CNFSAT.encode_mem_language_iff]
  have e (n) (w : Bits) :
      CNF.eval w (List.replicate (n+1) unit0)=Assignment.get w 0 := by
    induction n with
    | zero => simp [unit0,CNF.eval,Clause.eval,Lit.eval,Lit.pos]
    | succ n ih =>
      rw [List.replicate_succ,CNF.eval_cons,ih]
      simp [unit0,Clause.eval,Lit.eval,Lit.pos]
  have h (w : Bits) :
      CNF.eval w (source n b)=true ↔ Assignment.get w 0=true ∧ b=true := by
    rw [source,CNF.eval_append,e]
    simp only [CNF.eval_cons,CNF.eval_nil,other,Clause.eval,Lit.eval,Lit.negVar,
      List.any_cons,List.any_nil]
    cases Assignment.get w 0 <;> cases b <;> decide
  exact ⟨fun ⟨w,t⟩ => ((h w).mp t).2,fun v => ⟨[true],(h _).mpr ⟨rfl,v⟩⟩⟩

theorem typed_input (n : ℕ) (b : Bool) : (source n b).Is3CNF := by
  intro c e
  rcases List.mem_append.mp e with h|h
  · rw [(List.mem_replicate.mp h).2];rfl
  rw [List.mem_singleton.mp h];rfl

theorem input_size (n : ℕ) (b : Bool) : (input n b).length=14*(n+2) := by
  have q (l : ℕ) : (CNF.encode (List.replicate l unit0)).length=14*l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [List.replicate_succ,CNF.encode_cons,List.length_append,List.length_append,
        show unit0.encode.length=12 from rfl,ih,List.length_cons,List.length_cons,List.length_nil]
      omega
  rw [input,source,CNF.encode_append,List.length_append,q]
  have g : (CNF.encode [other b]).length=14 := by cases b <;> rfl
  omega

theorem data (n : ℕ) (b : Bool) : Overall.clean (sample n b) ∧
    Elevator.Middle.asks (sample n b) ∧ (sample n b).length=12+42*(n+2) ∧
    (Tandem.test (sample n b) ↔ b=true) := by
  have v := Overall.yes (input n b)
  refine ⟨(Overall.viable _).mpr v,(Overall.verdict _).mpr v,?_,
    (Tandem.original _).trans (real n b)⟩
  rw [sample,Tandem.middle,Overall.word_size,Overall.exact_size,input_size]
  omega
theorem table (n : ℕ) (b p q s : Bool) :
    count (occupiedBit p q (sample n b) s)=if p=s ∨ q=s ∨ b=true then 20 else 19 := by
  have h := data n b
  rw [counts h.1]
  simp only [h.2.2.2]
theorem loop_at (n : ℕ) (b p q s : Bool) :
    canFill p q (sample n b) s ↔ p=s ∨ q=s ∨ b=true := by
  have h := data n b
  rw [point h.1,h.2.2.2]

theorem cofinal (n : ℕ) : ∃ z : Bits, n≤z.length ∧ Overall.clean z ∧
    Elevator.Middle.asks z ∧ ¬Tandem.test z := by
  obtain ⟨k,q,r,h⟩ := data n false
  exact ⟨_,by rw [r];omega,k,q,fun t => Bool.false_ne_true (h.mp t)⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
