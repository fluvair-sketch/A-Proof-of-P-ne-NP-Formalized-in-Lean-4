import OwnHorizontal
import OwnReach
import OwnVisitFive

/-! There is also a single physical high-bit read. At this
instant all admissible predicates accept the true pair, with no
price hypothesis. The counterfactual word has the same prefix
through both addresses. This does not imply the two answers coincide. -/
namespace CoastlineQ.Own.Instant
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) (x : Qualified A) {t : ℕ}
    {c : Cfg 1 (machine A).toTM.Q}

theorem distinct (h : ℕ) : Function.Injective (high h) := by
  intro i k e
  fin_cases i <;> fin_cases k <;> first | rfl | simp [high,Tickets.two] at e

theorem fit (p : (machine A).toTM.reachesIn t (packet A x).cfg c)
    (u : t<(packet A x).d) (l : Time.ready j A≤length A x) :
    NativeFits (packet A x).w t (viewMeta c) (high (verdictAddr j)) := by
  have bounds := probeExactRadius ((probeExact_iff _ _ _ _).mpr p) (Size.initial A x)
  obtain ⟨i,w,o⟩ := bounds
  have a := Time.fits A x l t u
  have room := Size.spare A x
  exact ⟨a.1,by omega,by omega,by omega,a.2.2.2.2⟩

def queryAt (t : ℕ) (v : Ink) :=
  query (machine A) (packet A x).w t (Park.header A) (high (verdictAddr j)) v

theorem same_start (t : ℕ) (v : Ink) :
    (queryAt A x t v).take (width (packet A x).w-4) =
      (Time.word A (length A x) t).take (width (packet A x).w-4) := by
  let w := (packet A x).w
  let a := high (verdictAddr j)
  let h := typedInvHeader (machine A) w t (Park.header A) ++
    (keepAddressBits w (a 0) ++ keepAddressBits w (a 1))
  have eq : width w-4=h.length := by
    simp only [h,List.length_append,head_size,address_size,width];omega
  change (query (machine A) w t (Park.header A) a v).take (width w-4) =
    (query (machine A) w t (Park.header A) a ink).take (width w-4)
  rw [format,format,eq]
  exact (List.take_left ..).trans (List.take_left ..).symm

structure Event (t : ℕ) (c : Cfg 1 (machine A).toTM.Q) : Prop where
  actual : (machine A).toTM.reachesIn t (packet A x).cfg c
  fixed : viewMeta c=Park.header A
  unique : ∀ s f, (machine A).toTM.reachesIn s (packet A x).cfg f →
    f.state=(zones A).readHi → t=s ∧ c=f
  time : Size.width (length A x)/256<t+5
  fits : t+5≤(packet A x).d
  final : ∃ f, (machine A).toTM.reachesIn 5 c f ∧ (machine A).toTM.halted f ∧
    f.output.cells 1=Γ.zero

def seen (c : Cfg 1 (machine A).toTM.Q) : Ink :=
  fun i => viewCell c (high (verdictAddr j) i)

theorem true_pair (e : Event A x t c) (big : Time.ready j A≤length A x) :
    seen A c≠ink ∧
      (∀ C, candidate (packet A x) C → Binary.observe C (queryAt A x t (seen A c))=true) ∧
      queryAt A x t (seen A c)≠Time.word A (length A x) t := by
  have no : seen A c≠ink := by
    intro eq
    exact Truth.absent A x t ⟨c,(probeExact_iff _ _ _ _).mpr e.actual,
      e.fixed.symm,fun i => congrFun eq.symm i⟩
  have l : t<(packet A x).d := by have := e.fits;omega
  have ok := Time.fits A x big _ l
  have good := Own.legal A x
  refine ⟨no,fun C h => ?_,fun same => no ?_⟩
  · have go : c.state≠(machine A).toTM.qhalt := by
      change (viewMeta c).state≠_
      rw [e.fixed];exact (laws A).liveHi
    have g := Reach.must good.1 good.2 h e.actual l.le go _ (distinct _) ok.2.2.2.2
    change inv (packet A x) C t (Park.header A) _ (seen A c)=true
    rw [←e.fixed]
    exact g
  exact (injective (raw:=machine A) good.1.fit ok ok same).2.2.2

theorem visit (norm : Reset.marked A) :
    ∃ N, ∀ x : Qualified A, N≤length A x →
      ∃ t c, Event A x t c ∧ seen A c≠ink ∧
        (∀ C, candidate (packet A x) C → Binary.observe C (queryAt A x t (seen A c))=true) ∧
        queryAt A x t (seen A c)≠Time.word A (length A x) t := by
  obtain ⟨_,H,g⟩ := Park.paid A norm
  refine ⟨max (max H (Time.ready j A)) (max 65536 (2^(machine A).w)),fun x l => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨v,w⟩ := max_le_iff.mp a
  obtain ⟨t,small,c,r,h⟩ := Visit.first A x
  have ok := Own.legal A x
  obtain ⟨G,⟨wf,safe,test⟩,_⟩ := g x v
  have fits := fit A x r small w
  have go : c.state≠(machine A).toTM.qhalt := h ▸ (laws A).liveHi
  have forced := Reach.must ok.1 ok.2 (C:=G) ⟨wf,safe⟩ r small.le go _
    (distinct (verdictAddr j)) fits.2.2.2.2
  have fixed := Park.pins A (test _ _ _ _ fits forced) h
  have one : c.output.head=1 := congrArg Meta.outHead fixed
  obtain ⟨f,five,halt,answer,time⟩ := Visit.five A x r h one
  have late := Bus.true_time A x ((machine A).toTM.reachesIn_trans r five) halt b
  have e : Event A x t c :=
    ⟨r,fixed,fun _ _ u a => Visit.unique A x r u h a,late,time,f,five,halt,answer⟩
  exact ⟨t,c,e,true_pair A x e w⟩

end
end CoastlineQ.Own.Instant
#print axioms CoastlineQ.Own.Instant.same_start
#print axioms CoastlineQ.Own.Instant.true_pair
#print axioms CoastlineQ.Own.Instant.visit
