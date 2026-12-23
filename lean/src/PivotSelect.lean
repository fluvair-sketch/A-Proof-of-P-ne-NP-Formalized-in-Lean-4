import PivotSearch

/-! Conditional simultaneous selection, uniformly across the
original self packets. A maximizer is obtained together with its
first failure, not a code that passes that failure. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

open BarrierRoundTrip
variable {A : TM k} {pad : ℕ} {i : Bool} {q : Polynomial ℕ}

def response (A : TM k) (pad : ℕ) (r c : Bits) :=
  event A pad r ∧
  legal (widthOf A) (stateOf A) true (page A pad) r c ∧
    rawTest (page A pad) c r≠[true]

theorem enough (d : Coast.Contract dom body Shore.width q)
    (v : pair p r∈firstRow q A) : p∈polyExistsLang q (firstRow q A) := by
  have l : (pairSnd (pair p r)).length=Shore.width (pairFst (pair p r)) := v.1
  rw [pairFst_pair,pairSnd_pair] at l
  exact mem_polyExistsLang.mpr ⟨r,l.trans_le (d.bound p),v⟩

theorem first (eq : P = NP) (d : Coast.Contract dom body Shore.width q) (A : TM k) :
    ∃ F∈FP, ∀ pad, real A pad → event A pad (F (page A pad)) := by
  obtain ⟨F,g,v⟩ := ReturnSearch.selector eq q (row_fast eq q A)
  refine ⟨F,g,fun pad h => ?_⟩
  obtain ⟨r,e,_⟩ := forced h
  have b := enough d ((event_iff d h r).mpr e)
  exact (event_iff d h _).mp (v _ b).2

theorem adequate (h : real A pad) {U : Finset Bits} (m : rows (page A pad) U)
    (x : First (page A pad) U (order A pad) r)
    (a : legal (widthOf A) (stateOf A) true (page A pad) r c) : rawTest (page A pad) c r≠[true] := by
  have l := (m _).mp x.member
  have e : faithful U (order A pad) :=
    coding (P:=Verdict.pack A pad) (F:=Verdict.rule A) (fun i t => (m i).mp t)
  exact (common x e).2 _ ((express (align h m l).1).mp a)

theorem produce (eq : P = NP) (d : Coast.Contract dom body Shore.width q) (A : TM k) :
    ∃ G∈FP, ∀ pad r, real A pad → event A pad r →
      response A pad r (G (pair (page A pad) r)) := by
  obtain ⟨G,g,f⟩ := ReturnSearch.sigma_selector eq (Polynomial.X^3) q
    (trial_fp (widthOf A) (stateOf A) true)
  refine ⟨G,g,fun pad r h e => ?_⟩
  let p := page A pad
  have e₀ : pair p r∈firstRow q A := (event_iff d h r).mpr e
  have v : pair p r∈prefixSet q (widthOf A) (stateOf A) true := e₀.2.1
  obtain ⟨_,u⟩ := f _ v
  have t := (check (u:=widthOf A) (b:=stateOf A) (i:=true) (r:=r) (c:=G (pair p r))
    d (uniformCompactDomain_own A pad)).mp (mem_polyForallLang.mpr u)
  obtain ⟨U,z⟩ := universal p
  exact ⟨e,t,adequate h z ((reform d h z r).mp e₀) t⟩

theorem together (eq : P = NP) (A : TM k) :
    ∃ F∈FP, ∃ G∈FP, ∀ pad, real A pad →
      response A pad (F (page A pad)) (G (page A pad)) := by
  obtain ⟨q,d⟩ := contract
  obtain ⟨F,f,x⟩ := first eq d A
  obtain ⟨G,g,y⟩ := produce eq d A
  have s := mem_FP_comp (mem_FP_pair id_mem_FP f) g
  exact ⟨F,f,_,s,fun pad h => y pad _ h (x _ h)⟩

def inlet (p : Bits) := Overall.compress (Overall.source p)
theorem public_board (eq : P = NP) (A : TM k) :
    ∃ F∈FP, ∃ G∈FP, ∀ pad, real A pad →
      let z := inlet (page A pad)
      Elevator.Middle.asks z ∧ response A pad (F z) (G z) := by
  obtain ⟨F,f,G,g,q⟩ := together eq A
  have a := mem_FP_comp (Elevator.Middle.col_fp false) f
  have b := mem_FP_comp (Elevator.Middle.col_fp false) g
  refine ⟨_,a,_,b,fun pad h => ⟨(Overall.verdict _).mpr (Overall.yes _),?_⟩⟩
  dsimp only [Function.comp_apply,inlet]
  rw [Overall.hit,Overall.fixed,(Overall.actual _ _).1]
  exact q _ h

end
end KnotRoundTrip.Next.Shore.Pivot
