import AnyCost

/-! Candidate middle word produced in FP on every input. It is the project's exact physical board on every yes instance, including its unbounded labelled address frame. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Token Request)
variable {d : Bool} {A : W → W} {g : W → ℕ}
def testRow (z : W) (i : ℕ) := test z (Scope.ask (Scope.Arity.arity (text z)) i)
def one (z : W) (i : ℕ) (b : Bool) :=
  (text z).length+1 ≤ i ∨ test z ((i,b),(i,b),(i,b))
def request (z : W) (i : ℕ) (b : Bool) :=
  (i%2=0 ∧ one z (i/2) b) ∨ (i%2≠0 ∧ (b=false ∨ testRow z (i/2)))
def column (z : W) (d : Bool) := Assignment.ofFn (Scope.Arity.cells (text z))
  (fun i => decide (¬request z i d))
def middle (z : W) := Overall.print (column z false) (column z true)

theorem panel_fp (s : A∈FP) (u : UnaryFn g) : FPPred (fun z => testRow (A z) (g z)) :=
  test_fp s (q:=fun z => Scope.ask (Scope.Arity.arity (text (A z))) (g z))
    (Scope.questions (Scope.Arity.arity_fp.comp (mem_FP_comp s text_fp)) u)
theorem one_fp (s : A∈FP) (u : UnaryFn g) (b : Bool) : FPPred (fun z => one (A z) (g z) b) := by
  have v : Token (fun z => (g z,b)) := ⟨u,FPPred.const (b=true)⟩
  have m := test_fp s (q:=fun z => ((g z,b),(g z,b),(g z,b))) ⟨v,v,v⟩
  exact (FPPred.le ((UnaryFn.length (mem_FP_comp s text_fp)).add (UnaryFn.const 1)) u).or m
theorem cheap (b : Bool) : FPPred (fun z => request (pairFst z) (pairSnd z).length b) := by
  have y := UnaryFn.index.div (UnaryFn.const 2)
  have k := FPPred.eq (UnaryFn.index.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  exact (k.and (one_fp pairFst_mem_FP y b)).or
    (k.not.and ((FPPred.const (b=false)).or (panel_fp pairFst_mem_FP y)))
theorem column_fp (b : Bool) : (fun z => column z b)∈FP := by
  have u := (Scope.volume_fp Scope.Arity.arity_fp).comp text_fp
  unfold column Assignment.ofFn
  apply bitwise_mem_FP u.mem_FP (cheap b).not.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
theorem middle_fp : middle∈FP := Overall.print_fp (column_fp false) (column_fp true)

theorem at_row (t : Scope.Probe (Scope.Arity.arity (text z))) :
    onBoard z (Scope.ask (Scope.Arity.arity (text z)) (Scope.index t)) := by
  rw [Scope.decoded]
  simp only [onBoard,pins,Scope.forget,Scope.castMark,Finset.forall_mem_insert]
  exact ⟨t.1.1.isLt,t.2.1.1.isLt,fun y h => by rw [Finset.mem_singleton.mp h];exact t.2.2.1.isLt⟩
theorem row_correct (s : Tandem.test z)
    (h : i<Scope.slots (Scope.Arity.arity (text z))) :
    testRow z i ↔ Scope.Arity.extension (text z) i := by
  obtain ⟨t,rfl⟩ := Scope.all_questions h
  have f := at_row t
  rw [testRow,test_exact s f,witness f];rfl
theorem one_correct (s : Tandem.test z) (i : ℕ) (b : Bool) :
    one z i b ↔ Overall.supported (text z) i b := by
  by_cases h : i<(text z).length+1
  · have f : onBoard z ((i,b),(i,b),(i,b)) := by simp [onBoard,pins];omega
    rw [one,or_iff_right (not_le.mpr h),test_exact s f,witness f]
    simp only [Scope.satisfied,and_self,Overall.supported,h,true_implies]
  exact iff_of_true (.inl (le_of_not_gt h)) (Overall.tail ((yes _).mpr s) _ (le_of_not_gt h) b)
theorem authentic (s : Tandem.test z) (d : Bool) :
    column z d=Scope.Arity.data (text z) d := by
  apply List.ext_getElem
  · simp only [column,Assignment.ofFn_length,Scope.Arity.size]
  intro i _ h
  have b := h.trans_eq (Scope.Arity.size _ _)
  have r : i/2<Scope.slots (Scope.Arity.arity (text z)) := by
    change i<2*Scope.slots (Scope.Arity.arity (text z)) at b
    omega
  have correct : request z i d ↔ Scope.Arity.usable (text z) i d := by
    rw [request,one_correct s,row_correct s r,Scope.Arity.usable]
  simp only [column,Scope.Arity.data,Assignment.ofFn,List.getElem_map,List.getElem_range,
    correct,Scope.Arity.entry ((Scope.live_source _).mpr ((yes _).mpr s)) b d]
theorem genuine (s : Tandem.test z) : middle z=Scope.Arity.word (text z) := by
  rw [middle,authentic s,authentic s];rfl

end
end KnotRoundTrip.Next.AnyTicket
