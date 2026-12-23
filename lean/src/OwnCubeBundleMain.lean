import OwnCubeBundleOrder
import OwnCubeClockLoss
import OwnCubeBitPick

/-! One fixed pair of total programs generates the diagonal on
every negative page. No core is required as advice. The archive
contains separate paid codes, not a joint Q witness. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open PNP.Weaving (Supply)
open Trail
open scoped Classical
noncomputable section

structure Process (m : Machines) where
  writer : Algorithm
  reader : Algorithm
  honest : Honest reader.fn
  keeps : Keeps reader.fn
  prints : Prints reader.fn writer.fn
  legal : Chooses writer.fn
  same : Tries m.D.fn reader.fn writer.fn
  fastStep : tick writer.fn reader.fn∈FP

variable {m : Machines} {p : W} {n : ℕ} {T : Finset W}

theorem programs (eq : Complexity.P=Complexity.NP) (m : Machines) : Nonempty (Process m) := by
  have priceR : m.R.fn∈FP := ⟨m.R.power,m.R.k,m.R.M,m.R.time,m.R.run,m.R.poly⟩
  have priceD : m.D.fn∈FP := ⟨m.D.power,m.D.k,m.D.M,m.D.time,m.D.run,m.D.poly⟩
  obtain ⟨H,h,global,borrow⟩ := recommend eq priceR m.check
  obtain ⟨F,f,may,write,preferred⟩ := printer eq h borrow priceD m.chooses
  obtain ⟨w,ew⟩ := install_fn f
  obtain ⟨r,er⟩ := install_fn h
  subst F H
  exact ⟨w,r,global,borrow,write,may,preferred,procedure f h⟩

structure Output (m : Machines) (q : Process m) (p : W) (n : ℕ) (T : Finset W) : Prop where
  final : Final q.writer.fn q.reader.fn p n T
  phase : ∀ t<n, (Trail.failure q.writer.fn q.reader.fn p t∈forcedSet p ↔ t<(forcedSet p).card) ∧
    (t<(forcedSet p).card → Fault p (answer q.writer.fn q.reader.fn p t)
      (Trail.failure q.writer.fn q.reader.fn p t))
  exact : ∀ t<n, ∀ u<n, ¬demand p (answer q.writer.fn q.reader.fn p t)
    (Trail.failure q.writer.fn q.reader.fn p u) ↔ u=t
  actual : ∀ t<n, let a := log q.writer.fn q.reader.fn p t
    (a.word p).length=4*p.length+10+(2*(Shore.width p+2)+(2*p.length^3+2))*t ∧
    q.writer.fn (a.word p)=answer q.writer.fn q.reader.fn p t ∧
    q.reader.fn (pair (a.word p) (answer q.writer.fn q.reader.fn p t))=
      Trail.failure q.writer.fn q.reader.fn p t
  fresh : Function.Injective (fun i : Fin n => answer q.writer.fn q.reader.fn p i)

theorem generate (q : Process m) (valid : p∈Shore.dom) (no : p∉Shore.Q) :
    ∃ n T, Output m q p n T := by
  obtain ⟨n,T,y⟩ := Trail.finish q.prints valid no
  refine ⟨n,T,y,fun _ h => y.phase valid no m.fav q.same q.keeps h,
    fun _ h _ l => y.diagonal h l,?_,y.no_reuse⟩
  intro t h
  obtain ⟨v,eq,_⟩ := y.prefixAt t h.le
  refine ⟨?_,rfl,rfl⟩
  rw [Trail.price v,eq]

theorem first_phase {q : Process m} (out : Output m q p n T) {r : W} (must : r∈forcedSet p) :
    ∃ t<n, t<(forcedSet p).card ∧ Trail.failure q.writer.fn q.reader.fn p t=r ∧
      Fault p (answer q.writer.fn q.reader.fn p t) r := by
  obtain ⟨t,l,eq⟩ := out.final.appears.mp (all_cores out.final.core must)
  obtain ⟨test,give⟩ := out.phase t l
  rw [eq] at test give
  exact ⟨t,l,test.mp must,eq,give (test.mp must)⟩

theorem escape {q : Process m} (out : Output m q p n T) (proper : forcedSet p⊂T) :
    let t := (forcedSet p).card
    let r := Trail.failure q.writer.fn q.reader.fn p t
    let c := answer q.writer.fn q.reader.fn p t
    t<n ∧ r∈T ∧ r∉forcedSet p ∧ Alone p T c r ∧
    ∃ U, Core p U ∧ r∉U ∧ ∃ z∈U, z≠r ∧ ¬demand p c z := by
  let t := (forcedSet p).card
  let r := Trail.failure q.writer.fn q.reader.fn p t
  let c := answer q.writer.fn q.reader.fn p t
  have l : t<n := (Finset.card_lt_card proper).trans_eq out.final.time
  have alone : Alone p T c r := (out.final.rows t l).2.1
  have gap : r∉forcedSet p := mt (out.phase _ l).1.mp (Nat.lt_irrefl _)
  obtain ⟨U,core,away⟩ := avoid_optional (out.final.core.typed r alone.1) gap
  refine ⟨l,alone.1,gap,alone,U,core,away,?_⟩
  by_contra! all
  refine core.whole ⟨c,alone.2.1,fun z h => ?_⟩
  have mem := Finset.mem_toList.mp h
  apply all z mem
  intro e
  have equal : z=r := e
  exact away (equal ▸ mem)

theorem joint (s : Supply) :
    ∃ (m : Machines) (q : Process m), ∀ k≥100*m.J,
      ∃ (x : Qualified m.A) (b : Port.Board (3*k)) (y : W) (n : ℕ) (T : Finset W),
        Scale s m k x b y ∧ Output m q b.page n T ∧
        2^(3*k)+1≤(forcedSet b.page).card ∧ (forcedSet b.page).card<n := by
  obtain ⟨m,atEach⟩ := Cube.main s
  obtain ⟨q⟩ := programs (Source.supply ⟨s⟩) m
  refine ⟨m,q,fun k h => ?_⟩
  obtain ⟨x,b,y,v⟩ := atEach k h
  obtain ⟨n,T,g⟩ := generate q b.valid v.data.qualified
  exact ⟨x,b,y,n,T,v,g,mandatory_size b v.data.pivot,
    (Finset.card_lt_card (v.data.proper _ g.final.core)).trans_eq g.final.time⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.generate
#print axioms CoastlineQ.Own.Cube.Bundle.escape
#print axioms CoastlineQ.Own.Cube.Bundle.joint
