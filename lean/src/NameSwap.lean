import LiftTight

/-! The same expansion with two variable names interchanged.
The header uses the two names equally often, so even the unary
encoding has the same length. The entire elevator formula is used,
with its variables disjoint from the guarded auxiliary formula. -/
namespace KnotRoundTrip.Next.NameSwap
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open scoped Classical
noncomputable section

/-- false pins the first variable to zero. true lets it copy bit 2. -/
def head (s : Bool) : CNF :=
  let a := if s then 0 else 1
  let b := if s then 1 else 0
  [[Lit.negVar b,Lit.negVar b,Lit.negVar b],
   [Lit.negVar a,Lit.pos 2,Lit.pos 2],
   [Lit.pos a,Lit.pos a,Lit.negVar 2]]

def pivot (x : W) : CNF := Classical.choose (Twin.from_empty (Guard.empty x))
theorem pivot_spec (x : W) :
    Guard.word x=(pivot x).encode ∧ (pivot x).Is3CNF ∧ CNF.eval [] (pivot x)=true :=
  Classical.choose_spec (Twin.from_empty (Guard.empty x))

def off (x : W) := (Guard.word x).length+3
def body (s : Bool) (z x : W) :=
  head s ++ ((pivot x).mapVar (·+2) ++ (expand z).mapVar (·+off x))
def text (s : Bool) (z x : W) := (body s z x).encode
def tap (s : Bool) (α : TotalAssignment) := if s then α 0 else α 1
def twist (α : TotalAssignment) : TotalAssignment := fun i =>
  if i=0 then α 1 else if i=1 then α 0 else α i

theorem again (α : TotalAssignment) : twist (twist α)=α := by
  funext i
  by_cases a : i=0
  · subst i;rfl
  by_cases b : i=1
  · subst i;rfl
  simp [twist,a,b]

theorem equal_size (z x : W) : (text false z x).length=(text true z x).length := by
  have t : (head false).encode.length=(head true).encode.length := rfl
  unfold text body
  simp only [CNF.encode_append,List.length_append,t]

theorem typed (z x : W) (s : Bool) : (body s z x).Is3CNF := by
  have h : (head s).Is3CNF := by
    intro c hc
    simp only [head,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> rfl
  intro c hc
  rcases List.mem_append.mp hc with q|q
  · exact h c q
  exact (List.mem_append.mp q).elim (((pivot_spec x).2.1.mapVar (·+2)) _)
    (((valid z).mapVar (·+off x)) _)

theorem text_fp (s : Bool) {m u : W → W} (f : m∈FP) (p : u∈FP) :
    (fun z => text s (m z) (u z))∈FP := by
  have g := mem_FP_comp p Guard.word_fp
  have t := CodeWindows.shift_fp (UnaryFn.const 2) g
  have r := CodeWindows.shift_fp ((UnaryFn.length g).add (UnaryFn.const 3))
    (mem_FP_comp f right_fast)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (head s).encode)
    (Cobham.appendFn_mem_FP t r)) fun z => ?_
  simp only [text,body,CNF.encode_append,Function.comp_apply,rightBoard,off,
    (pivot_spec (u z)).1,CodeWindows.shift_formula]

theorem htest (s : Bool) (α : TotalAssignment) :
    CNF.evalTotal α (head s)=true ↔ tap (!s) α=false ∧ tap s α=α 2 := by
  cases s <;>
    simp only [head,tap,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,
      CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
      Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal] <;>
    cases α 0 <;> cases α 1 <;> cases α 2 <;> decide

theorem evaluated (s : Bool) (z x : W) (α : TotalAssignment) :
    CNF.evalTotal α (body s z x)=true ↔ (tap (!s) α=false ∧ tap s α=α 2) ∧
      CNF.evalTotal (TapeCuts.skip 2 α) (pivot x)=true ∧
      CNF.evalTotal (TapeCuts.skip (off x) α) (expand z)=true := by
  rw [body,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    htest,TapeCuts.eval_shift,TapeCuts.eval_shift]

theorem stable (k : ℕ) (p : 2≤k) (α : TotalAssignment) :
    TapeCuts.skip k (twist α)=TapeCuts.skip k α := by
  funext i
  simp only [TapeCuts.skip,twist,ite_eq_right (show i+k≠0 by omega),
    ite_eq_right (show i+k≠1 by omega)]

theorem iso (s : Bool) (z x : W) (α : TotalAssignment) :
    CNF.evalTotal (twist α) (body (!s) z x)=CNF.evalTotal α (body s z x) := by
  apply Bool.eq_iff_iff.mpr
  rw [evaluated,evaluated,stable 2 le_rfl,stable (off x) (by unfold off;omega)]
  cases s <;> rfl

end
end KnotRoundTrip.Next.NameSwap
