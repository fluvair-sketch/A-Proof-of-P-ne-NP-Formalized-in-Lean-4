import CoastOffice

/-! A single checked code with all the original rows. Its failure
is detected from the source formula, while success is a pivotal
read on the paired whole-compression example. No claim of a supply. -/
namespace KnotRoundTrip.Next.Coast
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open CoastlineQ (Pass Target Original)
open scoped Classical
noncomputable section
variable {k n m : ℕ} {p c r x y z : W} {dom body bad : Language} {q : Polynomial ℕ} {width : W → ℕ}
open Overall (compress)
open Overall.Fold (anchor)
open Overall.Fold.Leaf (exhibit actual decision)
variable (h : Contract dom body width q)
variable {f : W → W}

def witnessBoard (f : W → W) (p c : W) (d : Bool) := exhibit [] (f (pair p c)) d
def sheet (f : W → W) (p c : W) (d : Bool) :=
  Overall.Fold.Leaf.raw (Overall.Fold.Leaf.stem [] (f (pair p c))) d

theorem fresh : ([] : W)∈SAT.language :=
  ⟨[],rfl,(CNF.satisfiable_iff_functionSatisfiable_internal _).mpr ⟨fun _ => false,rfl⟩⟩
theorem origin (f : W → W) (p c : W) (d : Bool) :
    sheet f p c d∈ThreeSAT.language ∧ compress (sheet f p c d)=witnessBoard f p c d :=
  Overall.Fold.Leaf.pressed _ _
theorem fast (t : f∈FP) (d : Bool) :
    (fun x => sheet f (pairFst x) (pairSnd x) d)∈FP ∧
    (fun x => witnessBoard f (pairFst x) (pairSnd x) d)∈FP := by
  have r := mem_FP_comp (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP) t
  have u := Overall.Fold.Leaf.root_fp d (constFn_mem_FP []) r
  have v := Overall.Fold.Leaf.exhibit_fp d (constFn_mem_FP []) r
  exact ⟨u,v⟩

theorem semantics (t : CoastlineQ.CorrectReduction bodyᶜ q f) (p c : W) :
    f (pair p c)∈SAT.language ↔ ¬Pass bodyᶜ q p c :=
  (Elevator.Screen.holds _).symm.trans (t p c)

include h
theorem crossover (t : CoastlineQ.CorrectReduction bodyᶜ q f) (M : TM k) (p c : W) :
    (witnessBoard f p c false∈decision M ↔ p∈dom ∧ Good body width p c) ∧
    (witnessBoard f p c false∈Overall.Cap.hardSpace ↔ ¬(p∈dom ∧ Good body width p c)) ∧
    witnessBoard f p c true∈Overall.Cap.hardSpace ∧
    (witnessBoard f p c false∈decision M ↔
      Elevator.Outside.mistake Elevator.Third.Tail.cheap
        (Elevator.Third.Tail.base (CoastlineQ.panel f p c))) := by
  have e : witnessBoard f p c false∈decision M ↔ Pass bodyᶜ q p c := by
    rw [witnessBoard,actual,and_iff_right fresh,semantics t,not_not]
  have j := semantics t p c
  rw [packet h] at j
  refine ⟨e.trans (packet h _ _),?_,?_,e.trans ?_⟩
  · rw [witnessBoard,Overall.Cap.transported,and_iff_right fresh,
      or_iff_right Bool.false_ne_true,j]
  · rw [witnessBoard,Overall.Cap.transported]
    exact ⟨fresh,.inl rfl⟩
  exact ((Elevator.Third.Tail.ambiguity _).2.trans
    ((not_congr (t _ _)).trans not_not)).symm

theorem original_on_board (t : CoastlineQ.CorrectReduction bodyᶜ q f) (M : TM k) (p : W) :
    Original dom width body p ↔
      ∃ c : W, c.length≤p.length^3 ∧ witnessBoard f p c false∈decision M := by
  rw [original h]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  exact (packet h _ _).trans (crossover h t M _ _).1.symm

theorem paid (M : TM k) :
    ∃ f∈FP, (∀ d, (fun x => sheet f (pairFst x) (pairSnd x) d)∈FP) ∧
      (∀ p c d, compress (sheet f p c d)=witnessBoard f p c d) ∧
      ∀ p, Original dom width body p ↔
      ∃ c : W, c.length≤p.length^3 ∧ witnessBoard f p c false∈decision M := by
  obtain ⟨f,p,r⟩ := CoastlineQ.reduce_bad _ (P_compl h.cheap) q
  exact ⟨f,p,fun d => (fast p d).1,fun _ _ _ => (origin _ _ _ _).2,original_on_board h r M⟩
end
end KnotRoundTrip.Next.Coast
