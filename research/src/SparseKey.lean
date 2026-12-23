import SparseFrame
import MachineCodes

/-! Local finite control together with one computed answer bit.
Parameter a is available on every tick. On a genuine run only
the query states use that bit. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT 
open BarrierRoundTrip.OracleCompile (Job Code)
open scoped Classical
noncomputable section

variable {r k : ℕ}
abbrev Config (r k : ℕ) := OracleCfg r (Fin k)
abbrev Key (r k : ℕ) := Fin k × Γ × Γ × (Fin r → Γ) × Γ × Bool
def permitted (A : W → BooleanOracle) :=
  FPPred (fun z => A (pairFst z) (pairSnd z)=true)

def see (x : Config r k) (b : Bool) : Key r k :=
  (x.state,x.input.read,x.query.read,fun i => (x.work i).read,x.output.read,b)

variable {X : Type} {e a : X → W} {d : X → ℕ} {f : X → Config r k} {A : W → BooleanOracle}

theorem known {b : X → Bool} (h : reads e (fun x => b x=true)) (c : Bool) :
    reads e (fun x => b x=c) := by
  cases c
  · exact h.neg.iff fun x => by cases b x <;> decide
  exact h

theorem sensed (u : Named e d f) (a0 : emits e a) (v : permitted A)
    (p : ∀ x, inRange (d x) (f x)) (m : Key r k) :
    reads e (fun x => see (f x) (A (a x) (f x).query.oracleQuery)=m) := by
  have t : reads e (fun x => A (a x) (f x).query.oracleQuery=true) := by
    have c := a0.pair (precise u.query (fun x => (p x).2.1.le))
    exact (c.test v).iff fun x => by rw [pairFst_pair,pairSnd_pair]
  have k0 (j : Fin k) : reads e (fun x => (f x).state=j) :=
    (u.state.equal (emits.const e (stateCode j))).iff (fun x => state_inj.eq_iff)
  obtain ⟨s,i,q,w,o,b⟩ := m
  have wk : reads e (fun x => (fun l => ((f x).work l).read)=w) :=
    (every (p:=fun l x => ((f x).work l).read=w l)
      (fun l => peek (u.work l) (w l) (fun x => (p x).2.2.2 l))).iff
        (fun _ => funext_iff.symm)
  have ai := peek u.orig i (fun x => (p x).1)
  have aq := peek u.query q (fun x => (p x).2.1)
  have ao := peek u.out o (fun x => (p x).2.2.1)
  refine ((k0 s).both (ai.both (aq.both (wk.both (ao.both (known t b)))))).iff ?_
  intro x
  simp only [see,Prod.mk.injEq]

def perform (C : Code r k) (h : Key r k) (x : Config r k) : Config r k :=
  let (s,i,q,w,o,b) := h
  if s=C.halt then x else
    match C.query s with
    | some (yes,no) => {x with state:=if b then yes else no}
    | none =>
      let t := C.action s i q w o
      { state:=t.nextState
        input:=x.input.move t.inputDir
        query:=x.query.writeAndMove t.queryWrite t.queryDir
        work:=fun i => (x.work i).writeAndMove (t.workWrites i) (t.workDirs i)
        output:=x.output.writeAndMove t.outputWrite t.outputDir }

theorem exact_view (C : Code r k) (x : Config r k) (b : Bool) :
    perform C (see x b) x=C.advance x b := rfl

theorem transition (C : Code r k) (h : Key r k) (u : Named e d f) :
    Named e d (fun x => perform C h (f x)) := by
  obtain ⟨s,i,q,w,o,b⟩ := h
  by_cases z : s=C.halt
  · simpa only [perform,ite_eq_left z] using u
  cases y : C.query s with
  | some pair =>
    obtain ⟨m,n⟩ := pair
    simp only [perform,ite_eq_right z,y]
    exact ⟨u.width,emits.const e (stateCode (if b then m else n)),u.orig,u.query,u.out,u.work⟩
  | none =>
    simp only [perform,ite_eq_right z,y]
    let a := C.action s i q w o
    exact ⟨u.width,emits.const e (stateCode a.nextState),moved u.orig a.inputDir,
      issued u.query u.width a.queryWrite a.queryDir,issued u.out u.width a.outputWrite a.outputDir,
      fun j => issued (u.work j) u.width (a.workWrites j) (a.workDirs j)⟩

set_option synthInstance.maxSize 1024 in
theorem one_step (C : Code r k) (u : Named e d f) (a0 : emits e a) (v : permitted A)
    (p : ∀ x, inRange (d x) (f x)) :
    Named e d (fun x => C.advance (f x) (A (a x) (f x).query.oracleQuery)) := by
  apply packaged.mp
  exact switch (g:=fun h x => frame (d x) (perform C h (f x)))
    (sensed u a0 v p) (fun h => packaged.mpr (transition C h u))

end
end KnotRoundTrip.Next.Sparse
