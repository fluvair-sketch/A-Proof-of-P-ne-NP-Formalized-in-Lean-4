import ThirdWalk
import ThirdDepth
import Complexitylib.Classes.P.NormalForm

/-! A legal input sweep followed by the *same* original computation.
There is no need for the result of the sweep to be decoded or used.
It distinguishes histories even though the writable tapes are restored. -/
namespace Elevator.Third.Walk
open Complexity
open scoped Classical
noncomputable section
variable {n : ℕ} (M : TM n)

def liftCfg (c : Cfg n M.Q) : Cfg n (wrap M).Q :=
  ⟨Sum.inr c.state,c.input,c.work,c.output⟩

theorem mirror {c d : Cfg n M.Q} (s : M.step c=some d) :
    (wrap M).step (liftCfg M c)=some (liftCfg M d) := by
  have ne := TM.state_ne_qhalt_of_step s
  have ne' : (liftCfg M c).state ≠ (wrap M).qhalt := fun h => ne (Sum.inr.inj h)
  rw [TM.step,ite_eq_right ne] at s
  rw [TM.step,ite_eq_right ne',←Option.some.inj s];rfl

theorem follow {c d : Cfg n M.Q} {t : ℕ} (path : M.reachesIn t c d) :
    (wrap M).reachesIn t (liftCfg M c) (liftCfg M d) := by
  induction path with
  | zero => exact .zero
  | step s _ ih => exact .step (mirror M s) ih

theorem return_as (x : Bits) :
    (wrap M).reachesIn (2*x.length+4) ((wrap M).initCfg x) (liftCfg M (M.initCfg x)) := walk M x

theorem resume {x : Bits} {c : Cfg n M.Q} {t : ℕ} (r : M.reachesIn t (M.initCfg x) c) :
    (wrap M).reachesIn (2*x.length+4+t) ((wrap M).initCfg x) (liftCfg M c) :=
  (wrap M).reachesIn_trans (return_as M x) (follow M r)

theorem preserves {L : Language} {T : ℕ → ℕ} (ok : M.DecidesInTime L T) :
    (wrap M).DecidesInTime L (fun l => 2*l+4+T l) := by
  intro x
  obtain ⟨c,j,l,r,halt,y,no⟩ := ok x
  exact ⟨_,_,Nat.add_le_add_left l _,resume M r,congrArg Sum.inr halt,y,no⟩

theorem trajectory (x : Bits) {i : ℕ} (l : i≤x.length+1) :
    pos (wrap M) x i=i ∧ read (wrap M) x i=tape x i ∧
      ¬(wrap M).halted (run (wrap M) x i) := by
  have e : run (wrap M) x i=place M x (.inl 0) i := sim _ (forward M x l)
  rw [read_at,pos,e]
  exact ⟨rfl,rfl,by intro h;cases h⟩

theorem span (x : Bits) :
    arrival (wrap M) x (x.length+1) (x.length+1) :=
  ⟨(trajectory M x le_rfl).1,fun i e => ((trajectory M x e.le).1).trans_lt e⟩

theorem single (x y : Bits) (len : y.length=x.length)
    (e : samePast (wrap M) x y (x.length+1)) : x=y := by
  have r := (spatial _ _ _ _).mp e
  rw [(old_cross _ _ (span M x)).1] at r
  exact Depth.word_eq len r

theorem empty_net (U : Bits → Prop) (L : Language) (x : Bits) {j : ℕ} (le : x.length≤j) :
    ¬Depth.net U L x (wrap M) j := by
  rintro ⟨y,⟨_,len,d⟩,e⟩
  have a := before (wrap M) ((intersection _ _ _ _).mp e) (Nat.succ_le_succ le)
  exact d (by rw [single M x y len a])

theorem any_P {L : Language} (inP : L∈P) :
    ∃ (n : ℕ) (D : TM n) (p : Polynomial ℕ), D.DecidesInTime L p.eval ∧
      ∀ x : Bits, ¬D.halted (run D x (x.length+1)) ∧
        ∀ U, ∀ j≥x.length, ¬Depth.net U L x D j := by
  obtain ⟨n,F,p,g⟩ := mem_P_iff_decidesInTime_polynomial.mp inP
  refine ⟨n,wrap F,Polynomial.C 2 * Polynomial.X + Polynomial.C 4 + p,?_,
    fun x => ⟨(trajectory F x le_rfl).2.2, fun U _ l => empty_net F U L x l⟩⟩
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C] using
    preserves F g

end
end Elevator.Third.Walk
#print axioms Elevator.Third.Walk.preserves
#print axioms Elevator.Third.Walk.single
#print axioms Elevator.Third.Walk.any_P
