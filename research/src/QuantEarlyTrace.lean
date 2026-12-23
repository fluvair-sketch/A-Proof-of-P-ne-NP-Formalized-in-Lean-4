import QuantEarlyData
import QuantRows
import ThirdRun

/-! A finite interval description of the genuine trace from the supplied
configuration. Halting pads the trace by the same configuration. The
eventual halt in Negative need not occur by the chosen horizon. -/
namespace CoastlineQ.Quant.Early
open Complexity Complexity.TM KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

def changes (watch : Finset Writable) (ink : ℕ → Writable → Γ) (j : ℕ) :=
  watch.filter fun a => ink (j+1) a ≠ ink j a

private def point (ink : ℕ → Writable → Γ) (j : ℕ) (a : Writable) : Span :=
  ⟨j,j,a,ink j a⟩

private def extend (ink : ℕ → Writable → Γ) (H : ℕ) (e : Span) : Span :=
  if e.hi=H ∧ ink (H+1) e.cell=ink H e.cell then {e with hi:=H+1} else e

/-- Each watched cell opens one record at zero and one additional
record for each change of value. A write of the old value costs none. -/
theorem calendar (H : ℕ) (watch : Finset Writable) (ink : ℕ → Writable → Γ)
    (few : ∀ j<H, (changes watch ink j).card ≤ 2) :
    ∃ E, Calendar H watch ink E := by
  induction H with
  | zero =>
    refine ⟨watch.toList.map (point ink 0),by simp,?_,?_⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      refine ⟨le_rfl,le_rfl,Finset.mem_toList.mp ha,?_⟩
      intro j _ hj
      rw [Nat.eq_zero_of_le_zero hj]
      rfl
    · intro j hj a ha
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact ⟨_,List.mem_map_of_mem (Finset.mem_toList.mpr ha),rfl,le_rfl,le_rfl⟩
  | succ H ih =>
    obtain ⟨E,old⟩ := ih fun j lt => few j (by omega)
    let fresh := (changes watch ink H).toList.map (point ink (H+1))
    let L := E.map (extend ink H) ++ fresh
    have before (e : Span) (mem : e ∈ E) : extend ink H e ∈ L :=
      List.mem_append_left _ (List.mem_map_of_mem mem)
    have opened (a : Writable) (mem : a ∈ changes watch ink H) : point ink (H+1) a ∈ L :=
      List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr mem))
    refine ⟨L,?_,?_,?_⟩
    · have m := few H (Nat.lt_succ_self H)
      have n := old.size
      simp only [L,fresh,List.length_append,List.length_map,Finset.length_toList]
      omega
    · intro e he
      rcases List.mem_append.mp he with earlier|later
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp earlier
        obtain ⟨valid,limit,member,value⟩ := old.sound s hs
        rw [extend]
        split
        · rename_i openEnd
          have top := openEnd.1
          refine ⟨show s.lo ≤ H+1 by omega,le_rfl,member,?_⟩
          intro j lo hi
          change s.lo ≤ j at lo
          change j ≤ H+1 at hi
          change ink j s.cell = s.letter
          by_cases last : j=H+1
          · rw [last,openEnd.2]
            exact value _ (by omega) (by omega)
          exact value _ lo (by omega)
        · exact ⟨valid,by omega,member,value⟩
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp later
        have member := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
        refine ⟨le_rfl,le_rfl,member,?_⟩
        intro j lo hi
        rw [le_antisymm hi lo]
        rfl
    · intro j le a mem
      by_cases last : j=H+1
      · subst j
        by_cases same : ink (H+1) a = ink H a
        · obtain ⟨e,he,cell,lo,hi⟩ := old.cover H le_rfl a mem
          have endAt := le_antisymm (old.sound e he).2.1 hi
          have keep : e.hi=H ∧ ink (H+1) e.cell=ink H e.cell := ⟨endAt,by rw [cell,same]⟩
          refine ⟨_,before e he,?_⟩
          rw [extend,ite_eq_left keep]
          exact ⟨cell,lo.trans (Nat.le_succ _),le_rfl⟩
        · exact ⟨_,opened a (Finset.mem_filter.mpr ⟨mem,same⟩),rfl,le_rfl,le_rfl⟩
      obtain ⟨e,he,cell,lo,hi⟩ := old.cover j (by omega) a mem
      refine ⟨_,before e he,?_⟩
      rw [extend]
      split
      · exact ⟨cell,lo,le⟩
      · exact ⟨cell,lo,hi⟩

private def frame (P : Packet) (j : ℕ) := (Elevator.Third.tick P.D.toTM)^[j] P.cfg

private theorem nextFrame (P : Packet) (j : ℕ) :
    frame P (j+1) = Elevator.Third.tick P.D.toTM (frame P j) :=
  Function.iterate_succ_apply' _ _ _

variable {P : Packet} {j k : ℕ}

private theorem frozen (le : j≤k) (stop : P.D.toTM.halted (frame P j)) :
    frame P k = frame P j := by
  induction k, le using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [nextFrame,ih,Elevator.Third.stopped _ stop]

private theorem moving (go : ¬P.D.toTM.halted (frame P j)) :
    P.D.toTM.step (frame P j) = some (frame P (j+1)) := by
  rw [nextFrame,Elevator.Third.tick,TM.step,ite_eq_right go]
  rfl

private theorem radius (p : ℕ) (d : Dir3) : moveIndex p d ≤ p+1 := by
  cases d <;> simp [moveIndex]
  omega

private theorem fields (P : Packet) {B : ℕ} (base : metaAtMost B (viewMeta P.cfg)) (j : ℕ) :
    (frame P j).input.cells=P.cfg.input.cells ∧ metaAtMost (B+j) (viewMeta (frame P j)) := by
  induction j with
  | zero => exact ⟨rfl,base⟩
  | succ j ih =>
    obtain ⟨input,i,w,o⟩ := ih
    by_cases halt : P.D.toTM.halted (frame P j)
    · rw [frozen (Nat.le_succ _) halt]
      exact ⟨input,i.trans (by omega),w.trans (by omega),o.trans (by omega)⟩
    obtain ⟨same,pos,_⟩ := exactLocalStep (moving halt) input
    refine ⟨same,?_⟩
    rw [pos]
    exact ⟨(radius _ _).trans (by omega),(radius _ _).trans (by omega),
      (radius _ _).trans (by omega)⟩

private theorem changedHead (P : Packet) (j : ℕ) (a : Writable)
    (diff : viewCell (frame P (j+1)) a ≠ viewCell (frame P j) a) :
    a = .work (viewMeta (frame P j)).workHead ∨ a = .out (viewMeta (frame P j)).outHead := by
  by_cases halt : P.D.toTM.halted (frame P j)
  · exact (diff (by rw [frozen (Nat.le_succ _) halt])).elim
  rw [(exactLocalStep (moving halt) rfl).2.2 a] at diff
  cases a with
  | work i =>
    rw [nextCell] at diff
    split at diff
    · rename_i write
      exact Or.inl (congrArg Writable.work write.2)
    · exact (diff rfl).elim
  | out i =>
    rw [nextCell] at diff
    split at diff
    · rename_i write
      exact Or.inr (congrArg Writable.out write.2)
    · exact (diff rfl).elim

private theorem safe (h : Negative P.D P.w P.d P.cfg) (j : ℕ)
    (stop : P.D.toTM.halted (frame P j)) : viewCell (frame P j) (.out 1) ≠ Γ.one := by
  obtain ⟨T,f,path,halt,no⟩ := h.trace
  have done : frame P T = f := Elevator.Third.sim _ path
  have eq : frame P j = f := by
    rcases le_total T j with le|le
    · have endAt : P.D.toTM.halted (frame P T) := by rw [done];exact halt
      exact (frozen le endAt).trans done
    · exact (frozen le stop).symm.trans done
  rw [eq]
  exact no

theorem trace (P : Packet) (h : Negative P.D P.w P.d P.cfg) (H : ℕ) (cap : H≤P.d) :
    ∃ (ctrl : ℕ → Meta P.D.toTM.Q) (ink : ℕ → Writable → Γ)
      (watch : Finset Writable) (E : List Span),
    Small P.w H watch ctrl ∧ Calendar H watch ink E ∧
    ctrl 0=viewMeta P.cfg ∧ ink 0=viewCell P.cfg ∧ Writable.out 1∈watch ∧
    (∀ j<H, Writable.work (ctrl j).workHead∈watch ∧ Writable.out (ctrl j).outHead∈watch) ∧
    (∀ j<H, (ctrl j).state≠P.D.toTM.qhalt →
      let wr := ink j (.work (ctrl j).workHead)
      let o := ink j (.out (ctrl j).outHead)
      ctrl (j+1)=nextMeta P.D.toTM P.cfg.input.cells (ctrl j) wr o ∧
        ∀ a, ink (j+1) a=nextCell P.D.toTM P.cfg.input.cells (ctrl j) wr o a (ink j a)) ∧
    ∀ j≤H, (ctrl j).state=P.D.toTM.qhalt → ink j (.out 1)≠Γ.one := by
  let ctrl := fun j => viewMeta (frame P j)
  let ink := fun j => viewCell (frame P j)
  let work := fun j => Writable.work (ctrl j).workHead
  let out := fun j => Writable.out (ctrl j).outHead
  let workSet := (Finset.range H).image work
  let outSet := (Finset.range H).image out
  let watch := insert (Writable.out 1) (workSet ∪ outSet)
  obtain ⟨B,base,space⟩ := h.space
  have bounded (j : ℕ) (l : j≤H) : metaAtMost (2^P.w-1) (ctrl j) := by
    obtain ⟨_,i,w,o⟩ := fields P base j
    exact ⟨i.trans (by omega),w.trans (by omega),o.trans (by omega)⟩
  have few (j : ℕ) (_ : j < H) : (changes watch ink j).card ≤ 2 := by
    have sub : changes watch ink j ⊆ {work j,out j} := by
      intro a ha
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact changedHead P j a (Finset.mem_filter.mp ha).2
    apply (Finset.card_le_card sub).trans
    have n := Finset.card_insert_le (work j) ({out j} : Finset Writable)
    rw [Finset.card_singleton] at n
    exact n
  obtain ⟨E,c⟩ := calendar H watch ink few
  refine ⟨ctrl,ink,watch,E,⟨by omega,?_,bounded,?_⟩,c,rfl,rfl,Finset.mem_insert_self _ _,
    ?_,?_,fun j _ halt => safe h j halt⟩
  · have one : workSet.card ≤ H := Finset.card_image_le.trans (Finset.card_range _).le
    have two : outSet.card ≤ H := Finset.card_image_le.trans (Finset.card_range _).le
    have both := Finset.card_union_le workSet outSet
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro a mem
    rcases Finset.mem_insert.mp mem with rfl|m
    · have pos : 0 < P.w := Nat.zero_lt_of_lt h.stateFits
      have wide : 1 < 2^P.w := by simpa using Nat.pow_lt_pow_right (by decide : 1<2) pos
      exact Nat.le_sub_one_of_lt wide
    rcases Finset.mem_union.mp m with hw|ho
    · obtain ⟨j,lt,rfl⟩ := Finset.mem_image.mp hw
      exact (bounded j (Finset.mem_range.mp lt).le).2.1
    · obtain ⟨j,lt,rfl⟩ := Finset.mem_image.mp ho
      exact (bounded j (Finset.mem_range.mp lt).le).2.2
  · intro j lt
    have mem := Finset.mem_range.mpr lt
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem work mem)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem out mem))⟩
  · intro j _ go
    exact (exactLocalStep (moving (P:=P) (j:=j) go) (fields P base j).1).2

end
end CoastlineQ.Quant.Early
#print axioms CoastlineQ.Quant.Early.calendar
#print axioms CoastlineQ.Quant.Early.trace
