import OwnGridGuard

/-! A live exact prefix is a valid guard up to any deadline at most
its length. Its relation rejects all halting controls. No conclusion
is needed about a transition beyond the chosen prefix. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant Motion
open scoped Classical
noncomputable section

variable {M : TM 1} {T R b t : ℕ} {c f : Cfg 1 M.Q} {F : Model M}

theorem active (good : Correct F) (run : M.reachesIn T c f) (live : f.state≠M.qhalt)
    {m : Meta M.Q} (l : t≤T) (agree : Motion.same F m (ctrl M c t)) : m.state≠M.qhalt := by
  intro halt
  have stop := (good.halted _ _ agree.1).mp halt
  have endAt := end_only run l stop
  rw [endAt,ctrl,show frame M c T=f from Elevator.Third.sim _ run] at stop
  exact live stop

theorem prefix_valid (good : Correct F) (run : M.reachesIn T c f) (live : f.state≠M.qhalt)
    (small : radius M c T R) (le : b≤T) : Valid c b (test F c T R) where
  init := ⟨Nat.zero_le _,rfl,rfl,rfl,rfl⟩
  first := fun _ _ => rfl
  safe := by
    rintro t _ m ⟨l,e⟩ halt _
    exact active good run live l e halt
  step := by
    rintro t lt m ⟨l,e⟩ go w o work out
    have short := lt.trans_le le
    obtain ⟨_,u,v⟩ := small _ l
    have hw := e.2.2.1
    have ho := e.2.2.2
    have wh : w=data M c t (.work (ctrl M c t).workHead) := by
      rw [←hw]
      exact work ((member _).mpr (hw.trans_le u))
    have oh : o=data M c t (.out (ctrl M c t).outHead) := by
      rw [←ho]
      exact out ((member _).mpr (ho.trans_le v))
    subst w o
    obtain ⟨next,write⟩ := true_step run short
    obtain ⟨s,h⟩ := match_step good c.input.cells _ _ e go
      (data M c t (.work (ctrl M c t).workHead)) (data M c t (.out (ctrl M c t).outHead))
    refine ⟨⟨short,?_⟩,?_⟩
    · rw [next];exact s
    intro a letter held mem
    rw [held mem,write,h]

variable {P : Packet} {C : RawCircuit} {B : ℕ}

theorem earlier {F : Model P.D.toTM} {f : Cfg 1 P.D.toTM.Q}
    (good : Correct F) (path : P.D.toTM.reachesIn T P.cfg f) (live : f.state≠P.D.toTM.qhalt)
    (small : radius P.D.toTM P.cfg T R) (base : metaAtMost B (viewMeta P.cfg))
    (limit : B+P.d<2^P.w)
    (act : ∀ t m a v, NativeFits P.w t m a →
      (inv P C t m a v=true ↔ (test F P.cfg T R).rel t m a v)) (r : Bits) :
    clears P.D P.w (min T P.d) P.cfg P.state C r := by
  have le : B+min T P.d<2^P.w := by omega
  apply real_guard (prefix_valid good path live small (min_le_left T P.d)) base le _ P.state r
  intro t m a v fit
  refine (act t m a v fit).trans ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact visible base path h.1.1 h.1.2

/-- An unprojected successor may wrap the head fields. Its time
is still exact as long as it lies within the original clock. -/
theorem projected {F : Model P.D.toTM}
    (act : ∀ s m a v, NativeFits P.w s m a →
      (inv P C s m a v=true ↔ (test F P.cfg T R).rel s m a v))
    {m : Meta P.D.toTM.Q} {a : Addr} {v : Ink}
    (clock : t<2^P.w) (loc : ∀ i, addressAtMost (2^P.w-1) (a i))
    (seen : inv P C t m a v=true) :
    t≤T ∧ Motion.same F (Stop.project P.w m) (ctrl P.D.toTM P.cfg t) := by
  have low (p : ℕ) : Stop.clip P.w p<2^P.w :=
    (Stop.clipBound _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have ok : NativeFits P.w t (Stop.project P.w m) a := ⟨clock,low _,low _,low _,loc⟩
  have eq := Stop.sameQuery P.D P.w t m a v
  rw [show Stop.clip P.w t=t from Nat.fromBits_toBits clock] at eq
  change Binary.observe C (query P.D P.w t m a v)=true at seen
  rw [←eq] at seen
  exact ((act _ _ _ v ok).mp seen).1

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.prefix_valid
#print axioms CoastlineQ.Own.Slice.earlier
#print axioms CoastlineQ.Own.Slice.projected
