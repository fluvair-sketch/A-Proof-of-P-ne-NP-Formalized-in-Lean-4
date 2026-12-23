import FWShoreCode

/-! The candidate is allowed to accept additional facts.  Each old
    premise can have its own representative. The invariant concerns
    the labels of the newly activated consequences, including halts. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant NativeJoin
open Backward (view)
open ShoreFeature (label)
open scoped Classical
noncomputable section

variable {P : Packet} {e : Features} {U : Set Bits}
def expand (P : Packet) (e : Features) (U : Set Bits) : Set Bits :=
  {z | ∃ y ∈ U, y.length=width P.w ∧ label e y=label e z}

theorem contains {x : Bits} (m : x∈U) (l : x.length=width P.w) :
    x∈expand P e U := ⟨x,m,l,rfl⟩

theorem common (P : Packet) (e : Features) (U : Set Bits) :
    respects (joins P e) (expand P e U) := by
  rintro ⟨x,y⟩ m
  have eq := (joined.mp m).2.2
  change (∃ z ∈ U, z.length=width P.w ∧ label e z=label e x) ↔
    ∃ z ∈ U, z.length=width P.w ∧ label e z=label e y
  rw [eq]

/-- Two explicit ways that replacing a fact by a label mate can fail. -/
def MixedBan (P : Packet) (e : Features) (U : Set Bits) :=
  ∃ z ∈ banned P, z∈expand P e U

def MixedStep (P : Packet) (e : Features) (U : Set Bits) :=
  ∃ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
    r ∈ rows P ∧
    decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) ∧
    Staged.active P t m a v ∧ prior (view P (expand P e U)) t m a v=true ∧
    query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)
      ∉ expand P e U

theorem exact (stable : FullStable P U) :
    sound P (joins P e) (expand P e U) ↔ ¬MixedBan P e U ∧ ¬MixedStep P e U := by
  constructor
  · rintro ⟨a,_,d⟩
    refine ⟨?_,?_⟩
    · rintro ⟨z,g,h⟩
      exact Set.disjoint_left.mp d h g
    rintro ⟨r,t,m,u,v,ok,dec,act,old,off⟩
    exact off (a (Generated.step r t m u v ok dec act old))
  rintro ⟨avoid,step⟩
  refine ⟨?_,common P e U,Set.disjoint_left.mpr ?_⟩
  · intro z hz
    change Generated P (expand P e U) z at hz
    cases hz with
    | seed r a ok dec dist =>
      exact contains (stable (Generated.seed r a ok dec dist))
        (KnotRoundTrip.Next.Coast.Native.fixed ..)
    | step r t m a v ok dec act prev =>
      exact Classical.byContradiction (fun off => step ⟨r,t,m,a,v,ok,dec,act,prev,off⟩)
  intro z use no
  exact avoid ⟨z,no,use⟩

theorem new_activation (stable : FullStable P U) (fail : MixedStep P e U) :
    ∃ (r : Bits) (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
      r ∈ rows P ∧
      decodeTrialBits (k:=2) P.w P.state r = some (.closure t m a v) ∧
      Staged.active P t m a v ∧ prior (view P U) t m a v=false ∧
      prior (view P (expand P e U)) t m a v=true ∧
      query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)
        ∉ expand P e U := by
  obtain ⟨r,t,m,a,v,h,w,active,on,off⟩ := fail
  exact ⟨r,t,m,a,v,h,w,active,Bool.eq_false_iff.mpr (fun old =>
    off (contains (stable (Generated.step r t m a v h w active old))
      (KnotRoundTrip.Next.Coast.Native.fixed ..))),on,off⟩

/- Source-local tests use the full trace without demanding an efficient
   circuit for computing the full trace. Only the final code is charged. -/
def transfers (P : Packet) (e : Features) :=
  ¬MixedBan P e (traceSet P) ∧ ¬MixedStep P e (traceSet P)
def priceFor (P : Packet) (e : Features) :=
  bill P e (expand P e (traceSet P))

variable {k : ℕ} {A : TM k} {l : ℕ}
theorem compress (A : TM k) (l : ℕ) (e : Features)
    (ok : legal (Select.packet A l) e) (base : FullStable (Select.packet A l) U)
    (avoid : ¬MixedBan (Select.packet A l) e U)
    (step : ¬MixedStep (Select.packet A l) e U)
    (fee : bill (Select.packet A l) e (expand (Select.packet A l) e U)
       ≤ (Shore.page A l).length^3) : Shore.page A l∈Shore.Q :=
  settle A l e _ ok ((exact base).mpr ⟨avoid,step⟩) fee

theorem witness_from_substitution (own : Shore.real A l) (ok : legal (Select.packet A l) e)
    (fee : priceFor (Select.packet A l) e ≤ (Shore.page A l).length^3)
    (pass : transfers (Select.packet A l) e) :
    ∃ C : RawCircuit, C.WellFormed (width (Select.packet A l).w) ∧
      C.encode.length ≤ (Shore.page A l).length^3 ∧ Crossing.Full (Shore.page A l) C.encode := by
  have source := (start_negative (Select.packet A l) (Shore.negative own)).1
  obtain ⟨C,w,cost,all⟩ := produce A l e _ ok ((exact source).mpr pass)
  exact ⟨C,w,cost.trans fee,all⟩

theorem counterpressure (own : Shore.real A l) (ok : legal (Select.packet A l) e)
    (fee : priceFor (Select.packet A l) e ≤ (Shore.page A l).length^3) :
    let p := Select.packet A l
    MixedBan p e (traceSet p) ∨ MixedStep p e (traceSet p) := by
  intro p
  by_contra! none
  obtain ⟨C,_,cheap,full⟩ := witness_from_substitution own ok fee none
  exact Shore.no own ((Shore.original _).mpr ⟨full.1,_,cheap,full.2⟩)

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.exact
#print axioms FinalWeave.ShoreGuard.new_activation
#print axioms FinalWeave.ShoreGuard.compress
#print axioms FinalWeave.ShoreGuard.witness_from_substitution
#print axioms FinalWeave.ShoreGuard.counterpressure
