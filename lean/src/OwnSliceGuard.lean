import OwnSliceGuardPrefix

/-! Exact failures of a live slice. An original row fails precisely
at the first omitted transition, with the true two mandatory reads
and the true contents at each watched target. Positions outside
the watch set are not assigned additional restrictions here. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

variable {P : Packet} {C : RawCircuit} {F : Model P.D.toTM} {T R B : ℕ}
    {f : Cfg 1 P.D.toTM.Q} (good : Correct F)
    (path : P.D.toTM.reachesIn T P.cfg f) (live : f.state≠P.D.toTM.qhalt)
    (small : radius P.D.toTM P.cfg T R) (base : metaAtMost B (viewMeta P.cfg))
    (limit : B+P.d<2^P.w)
    (act : ∀ t m a v, NativeFits P.w t m a →
      (inv P C t m a v=true ↔ (test F P.cfg T R).rel t m a v))

include good path live small base limit act in
theorem fails_prior (r : Bits) (bad : ¬clears P.D P.w P.d P.cfg P.state C r) :
    ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure T m a v) ∧
      Staged.active P T m a v ∧ prior (inv P C) T m a v=true ∧
      inv P C (T+1) (Staged.after P m v) a (Staged.contents P m a v)=false := by
  have before := earlier good path live small base limit act r
  change testTrialBits P.D.toTM P.cfg (min T P.d) P.w P.state (inv P C) r=true at before
  change ¬testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true at bad
  rw [testTrialBits] at bad before
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none =>
    rw [dec] at bad
    exact (bad rfl).elim
  | some u =>
    rw [dec] at bad before
    cases u with
    | initial a => exact (bad before).elim
    | forbid t m a v =>
      apply False.elim
      apply bad
      simp only [testTrial]
      split
      · next hit =>
        cases e : inv P C t m a v with
        | false => rfl
        | true =>
          have clock : t<2^P.w := hit.1.trans_lt (by omega)
          obtain ⟨l,s⟩ := projected act clock (Stop.forbidBound dec) e
          exact (active good path live l s hit.2.1).elim
      rfl
    | closure t m a v =>
      have fail := mt (Stop.transition P (inv P C) t m a v).mpr bad
      have on : Staged.active P t m a v := by
        by_contra off
        exact fail (fun h _ => (off h).elim)
      have accepted : prior (inv P C) t m a v=true := by
        by_contra no
        exact fail (fun _ h => (no h).elim)
      have denied := Bool.eq_false_iff.mpr (fun z => fail (fun _ _ => z))
      have prev := NativeJoin.prior_at accepted Sum.inl (fun _ _ k => k)
        ((distinctB_correct _).mp on.2.2.1)
      have le : t≤T := ((act _ _ _ _ (Early.oldFits dec).1).mp prev).1.1
      have eq : t=T := by
        apply lt_or_eq_of_le le |>.resolve_left
        intro lt
        let Q : Packet := {P with d:=min T P.d}
        have limited : Staged.active Q t m a v := ⟨lt_min lt on.1,on.2⟩
        have hit := (Stop.transition Q (inv P C) t m a v).mp before limited accepted
        exact Bool.false_ne_true (denied.symm.trans hit)
      subst t
      exact ⟨m,a,v,rfl,on,accepted,denied⟩

include path small act in
theorem old_values {r : Bits} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure T m a v))
    (on : Staged.active P T m a v) (ok : prior (inv P C) T m a v=true) :
    Motion.same F m (viewMeta f) ∧ v (.inr false)=(f.work 0).read ∧
    v (.inr true)=f.output.read ∧ ∀ i, a i∈watch R → v (.inl i)=viewCell f (a i) := by
  obtain ⟨target,heads⟩ := Early.oldFits dec
  have old := (act _ _ _ _ target).mp (NativeJoin.prior_at ok Sum.inl
    (fun _ _ k => k) ((distinctB_correct _).mp on.2.2.1))
  have pair := (act _ _ _ _ heads).mp (NativeJoin.heads_available ok)
  have endAt : frame P.D.toTM P.cfg T=f := Elevator.Third.sim _ path
  have same := old.1.2
  change Motion.same F m (viewMeta (frame P.D.toTM P.cfg T)) at same
  rw [endAt] at same
  have room := small T le_rfl
  rw [endAt] at room
  have w := same.2.2.1
  have o := same.2.2.2
  have first : v (.inr false)=data P.D.toTM P.cfg T (.work m.workHead) :=
    pair.2 0 ((member _).mpr (w.trans_le room.2.1))
  have second : v (.inr true)=data P.D.toTM P.cfg T (.out m.outHead) :=
    pair.2 1 ((member _).mpr (o.trans_le room.2.2))
  rw [data,endAt,w] at first
  rw [data,endAt,o] at second
  refine ⟨same,first,second,fun i obs => ?_⟩
  rw [←endAt]
  exact old.2 i obs

include good path live small base limit act in
theorem fails (r : Bits) (bad : ¬clears P.D P.w P.d P.cfg P.state C r) :
    ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure T m a v) ∧
      Staged.active P T m a v ∧ Motion.same F m (viewMeta f) ∧
      v (.inr false)=(f.work 0).read ∧ v (.inr true)=f.output.read ∧
      ∀ i, a i∈watch R → v (.inl i)=viewCell f (a i) := by
  obtain ⟨m,a,v,d,on,ok,_⟩ := fails_prior good path live small base limit act r bad
  exact ⟨m,a,v,d,on,old_values path small act d on ok⟩

include path limit act in
theorem fails_of_boundary {r : Bits} {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
    (dec : decodeTrialBits (k:=2) P.w P.state r=some (.closure T m a v))
    (on : Staged.active P T m a v) (eq : Motion.same F m (viewMeta f))
    (work : v (.inr false)=(f.work 0).read) (out : v (.inr true)=f.output.read)
    (watched : ∀ i, a i∈watch R → v (.inl i)=viewCell f (a i)) :
    ¬clears P.D P.w P.d P.cfg P.state C r := by
  have endAt : frame P.D.toTM P.cfg T=f := Elevator.Third.sim _ path
  have fit := (Early.oldFits dec).1
  have addr (i : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a i) := by
    cases i with
    | inl j => exact fit.2.2.2.2 j
    | inr b =>
      cases b
      · exact Nat.le_sub_one_of_lt fit.2.2.1
      exact Nat.le_sub_one_of_lt fit.2.2.2.1
  have all (i : Fin 2 ⊕ Bool) (mem : extendAddr m a i∈watch R) :
      v i=viewCell f (extendAddr m a i) := by
    cases i with
    | inl j => exact watched j mem
    | inr b =>
      cases b
      · change _=viewCell f (.work m.workHead)
        rw [eq.2.2.1]
        exact work
      change _=viewCell f (.out m.outHead)
      rw [eq.2.2.2]
      exact out
  have ok : prior (inv P C) T m a v=true := by
    rw [prior,testAllKeep_iff]
    intro O u
    dsimp only
    split
    · apply (act _ _ _ _ ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1,fun i => addr (keepSelector O u i)⟩).mpr
      refine ⟨⟨le_rfl,?_⟩,fun i mem => ?_⟩
      · rw [ctrl,endAt]
        exact eq
      change v (keepSelector O u i)=data P.D.toTM P.cfg T _
      rw [data,endAt]
      exact all _ mem
    rfl
  intro good
  change testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true at good
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec] at good
  have hit := (Stop.transition P (inv P C) T m a v).mp good on ok
  have clock : T+1<2^P.w := lt_of_le_of_lt (show T+1≤P.d from on.1) (by omega)
  exact (Nat.lt_irrefl T) (projected act clock fit.2.2.2.2 hit).1

include good path live small base limit act in
theorem fails_iff (r : Bits) :
    ¬clears P.D P.w P.d P.cfg P.state C r ↔
    ∃ m a v, decodeTrialBits (k:=2) P.w P.state r=some (.closure T m a v) ∧
      Staged.active P T m a v ∧ Motion.same F m (viewMeta f) ∧
      v (.inr false)=(f.work 0).read ∧ v (.inr true)=f.output.read ∧
      ∀ i, a i∈watch R → v (.inl i)=viewCell f (a i) := by
  refine ⟨fails good path live small base limit act r,?_⟩
  rintro ⟨m,a,v,d,on,e,w,o,letters⟩
  exact fails_of_boundary path limit act d on e w o letters

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.fails_prior
#print axioms CoastlineQ.Own.Slice.old_values
#print axioms CoastlineQ.Own.Slice.fails
#print axioms CoastlineQ.Own.Slice.fails_iff
