import OwnFree

/-! The external label supplies one actual time shared by every
independent candidate. The price of a *set* of candidates has
disappeared. The terminal row is shared by all raw byte strings too. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j)

def rowAt (n τ : ℕ) := Tag.row (2*n+3) (Tag.finish A (τ+5))

structure Lock (x : Qualified A) (τ B : ℕ) : Prop where
  read : ∃ z, Instant.Event A x τ z ∧ Instant.seen A z≠ink ∧
    (∀ C, candidate (packet A x) C → Binary.observe C (Instant.queryAt A x τ (Instant.seen A z))=true)
  time : Time.late A x τ
  pair : ∀ C, candidate (packet A x) C → penalty (length A x) C.encode.length≤B →
    Binary.observe C (Time.word A (length A x) τ)=true
  target : ∀ code : Bits, code.length≤B → passes ((family A).packet x) code →
    Shore.rawTest ((family A).packet x) code (rowAt A (length A x) τ)≠[true]
  source : ¬Original Shore.dom Shore.width Shore.body ((family A).packet x)

theorem late {n τ : ℕ} (large : 268435456≤n) (h : Size.width n/256<τ+5) :
    Bus.horizon n≤τ+1 := by
  have r : 1≤Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have big : n≤Size.width n := Nat.le_mul_of_pos_right _ r
  unfold Bus.horizon
  omega

theorem lock (norm : Reset.marked A) :
    ∃ N, ∀ (x : Qualified A) (t B : ℕ), N≤length A x →
      Printed A x.val t → Outcome A x.val t B →
      Lock A x (last A x.val t-5) B := by
  obtain ⟨L,h⟩ := Instant.visit A norm
  refine ⟨max L 268435456,fun x t B l stamp ok => ?_⟩
  obtain ⟨wide,big⟩ := max_le_iff.mp l
  obtain ⟨τ,z,event,mismatch,truth,_⟩ := h x wide
  have e : last A x.val t=τ+5 := by
    obtain ⟨d,p,q⟩ := ok.path
    obtain ⟨f,u,v,_⟩ := event.final
    have g := (machine A).toTM.reachesIn_trans event.actual u
    exact le_antisymm ((machine A).toTM.reachesIn_le_halt p g v)
      ((machine A).toTM.reachesIn_le_halt g p q)
  have clock : last A x.val t-5=τ := by omega
  rw [clock]
  refine ⟨⟨z,event,mismatch,truth⟩,⟨late big event.time,by have := event.fits;omega⟩,
    ?_,?_,Own.no A x⟩
  · intro C cand price
    have c : candidate (Select.packet A x.val) C := by
      rw [←compatible A x.val (x:=x) rfl]
      exact cand
    have hit := force A x.val stamp ok C c price
    rw [clock] at hit
    exact hit
  intro code size pass
  have miss := (fail_one A x.val stamp ok code size pass).1
  rw [e,Shore.time_level] at miss
  exact miss

def united (A : TM j) (T L : ℕ → ℕ) :=
  ∃ N, ∀ n≥N, n/2≤spare A T n ∧
    ∀ y : Bits, y.length=spare A T n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
      Lock A x (elapsed A T n-5) (L n)

theorem gather {T L : ℕ → ℕ} (norm : Reset.marked A)
    (run : Pace.Exact (question L) A T) (gentle : Growth.modest T)
    (cube : ∃ N, ∀ n≥N, n^3≤L n) : united A T L := by
  obtain ⟨J,large⟩ := cube
  obtain ⟨H,make⟩ := Qualify.wide A
  obtain ⟨N,fill⟩ := free A T gentle H
  obtain ⟨M,finish⟩ := lock A norm
  obtain ⟨P,fast⟩ := gentle
  refine ⟨max (max J N) (max P M),fun n l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨j0,n0⟩ := max_le_iff.mp a
  obtain ⟨p0,m0⟩ := max_le_iff.mp b
  obtain ⟨room,get⟩ := fill n n0
  refine ⟨room,fun y width => ?_⟩
  obtain ⟨len,d,high,eq,stamp⟩ := get y width
  have size := (congrArg List.length eq).trans len
  have paid : (Shore.page A d).length^3≤L (Shore.page A d).length := by
    rw [size];exact large n j0
  have ok := win A d run paid stamp
  obtain ⟨f,r,h,good⟩ := ok.official
  have speed : T (Shore.page A d).length≤2^((Shore.page A d).length/128) := by
    rw [size];exact fast _ p0
  have real := make d high _ f speed r h good
  let x : Qualified A := ⟨d,real⟩
  have w : length A x=n := size
  have ticket := finish x (T (Shore.page A d).length) (L (Shore.page A d).length)
    (m0.trans_eq w.symm) stamp ok
  change Lock A x (last A d (T (Shore.page A d).length)-5) _ at ticket
  rw [elapsed_eq A T size,size] at ticket
  exact ⟨x,eq,w,ticket⟩

theorem polynomial (collapse : Complexity.P=Complexity.NP) (a : ℕ) (h : 3≤a) :
    ∃ (j : ℕ) (A : TM j) (T : ℕ → ℕ) (b : ℕ), BigO T (·^b) ∧
      Reset.marked A ∧ Pace.Exact (power a) A T ∧ united A T (·^a) := by
  obtain ⟨j,M,T,b,speed,norm,run⟩ := Pace.marked (fixed collapse a)
  exact ⟨j,M,T,b,speed,norm,run,gather M (L:=fun n => n^a) norm run
    (Growth.poly speed) ⟨1,fun _ l => Nat.pow_le_pow_right l h⟩⟩

end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.lock
#print axioms CoastlineQ.Own.Contest.gather
#print axioms CoastlineQ.Own.Contest.polynomial
