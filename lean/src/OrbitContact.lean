import Center

/-! # Two incompatible topologies on the SAME physical swap

A raw bit distinguishes a start from its adjacent port. When only public
observations invariant under the two-step return are retained, either
there is a simultaneous orientation, or adjacent pages on positive tapes
accumulate on the diagonal. Both statements are exact in the native model.
-/
namespace OrbitContact
open LivePairs PNP Book ZeroFiber QuotientWalk Invariant Observation
open Filter Topology
open scoped Classical
noncomputable section

def profile (x : Page) : Pointed := fun z => z.bit x

def visiblePair (q : Query) :=
  (profile (startAt q false),profile (Book.next false (startAt q false)))

def Contact := ∃ u : Pointed, (u,u) ∈ closure (visiblePair '' OnePoint.pos)

/-- Even translations leave the reading fixed. Odd words all act like the
same switch on stable readings; there is no dependence on which one. -/
theorem along {x y : Page} {w : List Bool} (p : Routes.Phys x w y) (z : Sensor) :
    (if w.length%2=0 then z.bit x else z.bit (Book.next false x)) = z.bit y := by
  induction p with
  | stay => rfl
  | @step t b tail r _ ih =>
    have one : z.bit (machine.J b t) = z.bit (Book.next false t) := by
      cases b
      · rfl
      · exact (z.stable t).symm
    have two : z.bit (Book.next false (machine.J b t)) = z.bit t := by
      rw [z.stable (machine.J b t)]
      cases b
      · exact (two_steps z.bit).mp z.stable t
      · exact congrArg z.bit (Book.invol true t)
    simp only [id_eq] at ih ⊢
    rw [List.length_cons,← ih,one,two]
    split <;> split <;> first | rfl | omega

/-- The two roles which are compared here are adjacent physical pages
on a live tape, not the same start address on two unrelated sources. -/
theorem correlate {q : Query} (on : yes q) (z : Sensor) :
    output q z = false ↔ (visiblePair q).1 z = (visiblePair q).2 z := by
  obtain ⟨w,h,odd,_⟩ := Routes.odd on
  have e := along h z
  rw [ite_eq_right (by omega)] at e
  change decide (flags z.bit q) = false ↔ z.bit (startAt q false) = z.bit (Book.next false (startAt q false))
  rw [e,decide_eq_false_iff_not,flags,not_not]

theorem criterion : ArithmeticTransfer.SourceTransfer ↔ Contact := by
  constructor
  · intro h
    choose q good mute using ZeroFiber.finite h
    obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset Sensor))
    have steady (z : Sensor) : ∃ t : Bool, ∀ᶠ s in U, (visiblePair (q s)).1 z = t := by
      apply (Ultrafilter.eventually_exists_iff (f:=U)
        (P:=fun t s => (visiblePair (q s)).1 z = t)).mp
      exact Eventually.of_forall fun s => ⟨_,rfl⟩
    choose u hu using steady
    have left : Tendsto (fun s => (visiblePair (q s)).1) U (𝓝 u) :=
      tendsto_pi_nhds.mpr fun z => tendsto_nhds_of_eventually_eq (hu z)
    have right : Tendsto (fun s => (visiblePair (q s)).2) U (𝓝 u) := by
      refine tendsto_pi_nhds.mpr fun z => (left.apply_nhds z).congr' ?_
      exact ((eventually_finset_mem_atTop z).filter_mono hU).mono fun s hs =>
        (correlate (good s) z).mp (mute s z hs)
    exact ⟨u,mem_closure_of_tendsto (left.prodMk_nhds right)
      (Eventually.of_forall fun s => ⟨q s,good s,rfl⟩)⟩
  · rintro ⟨u,boundary⟩
    apply Bridge.raw_iff.mpr
    intro orient
    obtain ⟨z,ok⟩ := ZeroFiber.universal orient
    have ev : Continuous (fun v : Pointed => v z) := continuous_apply z
    have left := (isOpen_discrete ({u z} : Set Bool)).preimage ev
    obtain ⟨_,⟨l,r⟩,q,hq,rfl⟩ := mem_closure_iff.mp boundary _ (left.prod left) ⟨rfl,rfl⟩
    have bad := (correlate hq z).mpr ((show (visiblePair q).1 z = u z from l).trans
      (show (visiblePair q).2 z = u z from r).symm)
    exact Bool.false_ne_true (bad.symm.trans (ok _ hq))

theorem visible_raw : ∃ k, ∀ q, RawWire.names k (startAt q false) ≠
    RawWire.names k (Book.next false (startAt q false)) := by
  obtain ⟨k,ok⟩ := RawWire.refine_level 0
  refine ⟨k,fun q e => ?_⟩
  have bad : (tag (startAt q false)).1.1 = (tag (Book.next false (startAt q false))).1.1 :=
    congrArg (fun t => t.1.1.1) (ok _ _ e)
  exact Bool.false_ne_true bad

/-- No such contact can be an exact diagonal pair over any finite tape. -/
theorem no_single {q : Query} (good : yes q) : (visiblePair q).1 ≠ (visiblePair q).2 := by
  intro eq
  obtain ⟨z,on⟩ := Atoms.atom good
  exact Bool.false_ne_true (((correlate good z).mpr (congrFun eq z)).symm.trans ((on q).mpr rfl))
end
end OrbitContact
