import PrintCover

/-! With a finite oracle, the names visited by any fixed clocked
code on a fixed unary input are listable in polynomial time from
the length. The exact number of transitions can be any fixed
polynomial and the code may be adaptive. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open Sparse (Config update path endFrame emits counts)

def atTime (j : Job) (A : BooleanOracle) (n t : ℕ) :=
  (path j.code A (rule n) t).query.oracleQuery
def touched (j : Job) (A : BooleanOracle) : Language :=
  {w | ∃ t < time j w.length, atTime j A w.length t=w}

theorem address (j : Job) {A : BooleanOracle} (p : Sparse.language A∈P) :
    (fun z => atTime j A (pairFst z).length (pairSnd z).length)∈FP := by
  let f := fun z => rule (pairFst z).length
  have v : f∈FP := (UnaryFn.length pairFst_mem_FP).mem_FP
  let F := endFrame j.code (fun _ => A) (fun _ => []) f (fun z => (pairSnd z).length)
  have t : F∈FP := Sparse.long_run j.code (Sparse.inactive p) (constFn_mem_FP []) v UnaryFn.index
  have a : emits F (fun x => pair [] (Sparse.frame ((pairSnd x).length+2)
      (path j.code A (f x) (pairSnd x).length))) := Sparse.source F
  have q := (Sparse.packaged.mp a.right).query
  exact emits.fp t (Sparse.precise q (fun x =>
    (Sparse.at_time j.code A (f x) (pairSnd x).length).2.1.le.trans (by omega)))

theorem visits (j : Job) (F : Finset W) : listed (touched j (oracle F)) := by
  have p := Sparse.finite _ F.finite_toSet
  refine ⟨_,Sparse.charged j id_mem_FP,_,address j p,?_⟩
  rintro w ⟨t,u,v⟩
  refine ⟨t,?_,?_⟩
  · change t<time j (rule w.length).length
    rwa [rule,List.length_replicate]
  simpa only [pairFst_pair,pairSnd_pair,rule,List.length_replicate] using v

theorem path_agree {r k : ℕ} (C : Code r k) {A B : BooleanOracle} (z : W) (t : ℕ)
    (v : ∀ i < t, A (path C A z i).query.oracleQuery=B (path C A z i).query.oracleQuery) :
    path C A z t=path C B z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have m := ih (fun i l => v _ (by omega))
    unfold path
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change update C A (path C A z t)=update C B (path C B z t)
    rw [update,update,←m,v t (by omega)]

theorem same_test (j : Job) {A B : BooleanOracle} (n : ℕ)
    (v : ∀ i < time j n, A (atTime j A n i)=B (atTime j A n i)) :
    test j A (rule n)=test j B (rule n) := by
  have q : (rule n).length=n := List.length_replicate
  have eq := path_agree j.code (z:=rule n) (A:=A) (B:=B)
    (time j (rule n).length) (fun i t => v i (by rwa [q] at t))
  apply Bool.eq_iff_iff.mpr
  rw [test,test,Sparse.same_tick,Sparse.same_tick]
  exact iff_of_eq (congrArg (fun y => y.output.cells 1=Γ.one) eq)

theorem jobs (n : ℕ) : {j : Job | j.number≤n}.Finite := by
  exact (Set.finite_Iic n).preimage Job.number_injective.injOn

def menu (n : ℕ) : Finset Job := (jobs n).toFinset
theorem entered {n : ℕ} {j : Job} (h : j.number≤n) : j∈menu n := (jobs _).mem_toFinset.mpr h

def excluded (m : ℕ) : Language :=
  {w | ∃ j∈menu m, ∃ F∈(Sparse.window m).powerset, w∈touched j (oracle F)}

theorem can_list (m : ℕ) : listed (excluded m) :=
  combine (menu m) (fun j => {w | ∃ F∈(Sparse.window m).powerset, w∈touched j (oracle F)})
    fun j _ => combine (Sparse.window m).powerset (fun F : Finset W => touched j (oracle F)) fun F _ => visits j F

end
end KnotRoundTrip.Next.Printability
