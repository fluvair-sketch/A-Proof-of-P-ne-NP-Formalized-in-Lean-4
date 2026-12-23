import OwnCubeBothIff

/-! There is one cutoff for all real single-fault rows, not a
cutoff selected after seeing each individual row. The same shortest
length and the same native width are used at every tick. -/
namespace CoastlineQ.Own.Cube.Level
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Saturation.Drop (Contract)
open Quant
open Context
open scoped Classical
noncomputable section

variable {ι : Type} {k l t u : ℕ} {A : TM k} {f : Rule ι} {r s w : Bits}
    {C D : RawCircuit} {q : Polynomial ℕ}

structure Event (A : TM k) (l t : ℕ) (r : Bits) (C : RawCircuit) : Prop where
  real : Bare.RealAt A l t r
  fault : Fault (Shore.page A l) C.encode r
  formed : C.WellFormed (width (Select.packet A l).w)

theorem determined (a : Bare.RealAt A l t r) (b : Bare.RealAt A l t s) : r=s := by
  obtain ⟨z,y,p,m,raw⟩ := a
  obtain ⟨u,v,g,k,tag⟩ := b
  have equal := TM.reachesIn_right_unique p g
  subst u
  have after := Option.some.inj (m.symm.trans k)
  subst v
  exact Slice.Code.inject (state:=(Select.packet A l).state) (Slice.Code.native (D:=machine A)) raw tag

theorem rises (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (a : Event A l t r C) (b : Event A l u s D) (earlier : t≤u)
    (pass : Passes (Select.packet A l) f C) : Passes (Select.packet A l) f D := by
  have hit := (rise law a.real a.fault a.formed).mp pass
  rcases earlier.eq_or_lt with h|h
  · subst u
    have eq := determined a.real b.real
    rw [eq] at hit
    exact (rise law b.real b.fault b.formed).mpr hit
  exact (Context.next big law a.real a.fault a.formed b.real b.fault b.formed h hit).1

def Cut (A : TM k) (l : ℕ) (f : Rule ι) (h : ℕ) :=
  ∀ t r C, Event A l t r C → (Passes (Select.packet A l) f C ↔ h≤t+1)

theorem threshold (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f) :
    ∃ h≤(Select.packet A l).d+1, Cut A l f h := by
  let P := Select.packet A l
  let live (t : ℕ) := ∃ r D, Event A l t r D ∧ Passes P f D
  by_cases ex : ∃ t, live t
  · obtain ⟨r,C,a,first⟩ := Nat.find_spec ex
    have less := (Chrono.miss a.real a.fault).time
    refine ⟨Nat.find ex+1,by omega,fun t w D b => ?_⟩
    exact ⟨fun stored => Nat.succ_le_succ (Nat.find_min' ex ⟨w,D,b,stored⟩),
      fun h => rises big law a b (Nat.le_of_succ_le_succ h) first⟩
  refine ⟨P.d+1,le_rfl,fun t w D b => ?_⟩
  have high : t<P.d := (Chrono.miss b.real b.fault).time
  exact iff_of_false (fun hold => ex ⟨t,w,D,b,hold⟩) (by omega)

def Profile (A : TM k) (l : ℕ) (q : Polynomial ℕ) (L : ℕ) (f : Rule ι) (h : ℕ) :=
  let p := Shore.page A l
  let P := Select.packet A l
  ∀ t r C, Event A l t r C →
    (Positive P f r ↔ h≤t+1) ∧ (SameRows p P f C ↔ t+1<h) ∧
    (SameWord p q P f C ↔ t+1<h) ∧
    IsLeast (Costs p q P (Context.table P (diagonal P f C))) (if h≤t+1 then L else 7) ∧
    coarse p q P f C=(if h≤t+1 then ∅ else Pool p P)

theorem profile {h : ℕ} (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (best : Crossing.shortest (Shore.page A l) w) (contract : Contract q)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (cut : Cut A l f h) : Profile A l q w.length f h := by
  intro t r C a
  have eq := cut t r C a
  have ok := (rise law a.real a.fault a.formed).symm.trans eq
  have copy := (word_iff (f:=f) own contract a.fault).trans ((not_congr eq).trans not_le)
  have row := (unaltered law a.fault a.formed).trans ((not_congr eq).trans not_le)
  have paid := least own big contract best f C
  have options := alternatives own contract f C
  refine ⟨ok,row,copy,?_,?_⟩
  · simpa only [amount,eq] using paid
  simpa only [eq] using options

theorem exact_profile (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (best : Crossing.shortest (Shore.page A l) w) (contract : Contract q)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f) :
    ∃ h≤(Select.packet A l).d+1, Profile A l q w.length f h := by
  obtain ⟨h,price,ok⟩ := threshold (by omega) law
  exact ⟨h,price,profile own big best contract law ok⟩

theorem sharp (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (best : Crossing.shortest (Shore.page A l) w) (contract : Contract q)
    {R : Bits → Bool} (ref : Reference (Select.packet A l) R)
    (h : ℕ) (i : ι) :
    let f := switch (Select.packet A l) R h i
    Reliable (Select.packet A l) (Shore.page A l).length f ∧ Profile A l q w.length f h := by
  obtain ⟨_,_,cap⟩ := Select.space A l
  have law := switch_ok (n:=(Shore.page A l).length) ((Nat.le_add_left ..).trans_lt cap) ref h i
  exact ⟨law,profile own big best contract law fun _ _ _ a =>
    (slide own contract ref h i a.real a.fault a.formed).2.1⟩

end
end CoastlineQ.Own.Cube.Level
#print axioms CoastlineQ.Own.Cube.Level.threshold
#print axioms CoastlineQ.Own.Cube.Level.exact_profile
#print axioms CoastlineQ.Own.Cube.Level.sharp
