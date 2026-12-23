import OwnCubeOptions
import OwnCubeMargin

/-! Extract the actual archived code at each required real row.
The index of a code in the history is deliberately different from
the internal time of its failed transition. Select the latest real
transition without changing the archive, the page or the core. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Saturation hiding W
open FinalWeave.Cube
open Port PNP.Replay
open scoped Classical
noncomputable section

variable {m : Machines} {q : Process m} {j E n l : ℕ} {A : TM j} {x : Qualified A}
    {T : Finset W} {b : Board E}

structure Record (q : Process m) (A : TM j) (l : ℕ) (b : Board E) where
  clock : Slot E → ℕ
  injective : Function.Injective clock
  step : ∀ i, Bare.RealAt A l (clock i) (b.row i)
  atRound : Slot E → ℕ
  before : ∀ i, atRound i<(forcedSet (Shore.page A l)).card
  code : Slot E → RawCircuit
  current : ∀ i, Trail.answer q.writer.fn q.reader.fn (Shore.page A l) (atRound i)=(code i).encode
  row : ∀ i, Trail.failure q.writer.fn q.reader.fn (Shore.page A l) (atRound i)=b.row i
  correct : ∀ i, Fault (Shore.page A l) (code i).encode (b.row i)
  wf : ∀ i, (code i).WellFormed (Coast.Native.width (Select.packet A l).w)
  last : Slot E
  latest : ∀ i, i≠last → clock i<clock last

theorem collect (out : Output m q (Shore.page A x.val) n T) (orig : Origin A x b)
    (big : 131072≤(Shore.page A x.val).length) : Nonempty (Record q A x.val b) := by
  have page : b.page=Shore.page A x.val := orig.1
  obtain ⟨t,distinct,step⟩ := Chrono.times orig
  have v : Shore.page A x.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A x.val
  obtain ⟨C,forced⟩ := Head.real_test x.property big
  obtain ⟨w,⟨_,key⟩,_⟩ := Head.unique (C:=C) forced out.final.core
  have outside := init_outside v (Shore.no x.property) (Head.spelling key).1
  have record (i : Slot E) : ∃ k : ℕ, k<(forcedSet (Shore.page A x.val)).card ∧
      ∃ c : RawCircuit, Trail.answer q.writer.fn q.reader.fn (Shore.page A x.val) k=c.encode ∧
        Trail.failure q.writer.fn q.reader.fn (Shore.page A x.val) k=b.row i ∧
        Fault (Shore.page A x.val) c.encode (b.row i) ∧
        c.WellFormed (Coast.Native.width (Select.packet A x.val).w) := by
    have req : b.row i∈forcedSet (Shore.page A x.val) := by
      rw [←page];exact member.mpr (compulsory (main_row b i))
    obtain ⟨k,_,low,eq,one⟩ := first_phase out req
    have ne : w≠b.row i := fun e => outside (e.symm ▸ req)
    obtain ⟨c,bytes,ok⟩ := Pinned.wellformed A key ((one.pass v w).mpr ne)
    rw [bytes] at one
    exact ⟨k,low,c,bytes,eq,one,ok⟩
  choose k h using record
  choose c data using fun i => (h i).2
  have pos : (Finset.univ : Finset (Slot E)).Nonempty :=
    ⟨⟨0,Nat.two_pow_pos _⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,last⟩ := Finset.exists_max_image Finset.univ t pos
  refine ⟨⟨t,distinct,step,k,fun i => (h i).1,c,fun i => (data i).1,
    fun i => (data i).2.1,fun i => (data i).2.2.1,fun i => (data i).2.2.2,a,?_⟩⟩
  exact fun i ne => lt_of_le_of_ne (last i (Finset.mem_univ i)) (fun e => ne (distinct e))

namespace Record

variable (s : Record q A l b)

abbrev Early (s : Record q A l b) := {i : Slot E // i≠s.last}

theorem distinct_rounds : Function.Injective s.atRound := by
  intro i k eq
  apply b.distinct
  rw [←s.row,←s.row,eq]

theorem early_count : Fintype.card s.Early+1=2^E := by
  let U := (Finset.univ : Finset (Slot E)).erase s.last
  have h : Fintype.card s.Early=U.card := by
    unfold Early
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext z; simp [U]
  rw [h]
  have e := Finset.card_erase_add_one (Finset.mem_univ s.last)
  simpa only [Finset.card_univ,Fintype.card_fin,U] using e

theorem early (wide : 0<E) : Nonempty s.Early := by
  have h := s.early_count
  have two := Nat.one_lt_two_pow wide.ne'
  exact Fintype.card_pos_iff.mp (by omega)

theorem positive (wide : 0<E) : 0<s.clock s.last := by
  obtain ⟨i⟩ := s.early wide
  exact (Nat.zero_le _).trans_lt (s.latest _ i.property)

theorem instance_at (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (core : Core (Shore.page A l) T) :
    Context.Instance A l T (fun i : s.Early => s.code i) (fun i => s.clock i)
      (fun i => b.row i) (s.code s.last) (b.row s.last) (s.clock s.last) :=
  ⟨real,big,core,fun i => ⟨s.wf i,(s.correct i).1⟩,
    fun i => s.step i,fun i => s.correct i,s.step _,s.correct _,s.wf _,fun i => s.latest _ i.property⟩

theorem terminal (real : Shore.real A l) :
    ∃ t z, (machine A).toTM.reachesIn t (Select.packet A l).cfg z ∧
      (machine A).toTM.halted z ∧ z.output.cells 1≠Γ.one ∧
      64*t≤(Select.packet A l).d ∧ ∀ i : s.Early, s.clock i+1<t := by
  obtain ⟨t,z,path,halt,no⟩ := (Shore.negative real).trace
  have cap := Runway.fraction A l real path
  obtain ⟨_,_,old,edge,_⟩ := s.step s.last
  have le := (machine A).toTM.reachesIn_le_halt ((machine A).toTM.reachesIn_snoc old edge)
    path halt
  exact ⟨t,z,path,halt,no,cap,fun i => (Nat.succ_lt_succ (s.latest _ i.property)).trans_le le⟩

end Record
end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.collect
#print axioms CoastlineQ.Own.Cube.Bundle.Record.instance_at
#print axioms CoastlineQ.Own.Cube.Bundle.Record.terminal
