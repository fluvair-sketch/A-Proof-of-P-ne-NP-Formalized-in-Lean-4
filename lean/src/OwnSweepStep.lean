import OwnSweepBand

/-! Spell a real KEEP row for each adjacent pair of frames. All
ordered tests at a given position see the same old work letter. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Backward AllBack
open RealAuthor (sourceMachine)
open scoped Classical
noncomputable section

variable {P : Packet} {t b : ℕ} {m : Meta P.D.toTM.Q} {v : NativeJoin.Old}
  {z y : Cfg 1 P.D.toTM.Q}

structure Edge (P : Packet) (t b : ℕ) (z y : Cfg 1 P.D.toTM.Q) (e : Lineage.Row P) : Prop where
  move : P.D.toTM.step z=some y
  ctrl : e.ctrl=viewMeta z
  old : ∀ i, e.old i=viewCell z (extendAddr (viewMeta z) addr i)
  next : Staged.after P e.ctrl e.old=viewMeta y
  values : ∀ i, Staged.contents P e.ctrl addr e.old i=viewCell y (addr i)
  all : facts P (jointly P b) t e.ctrl addr e.old
  kept : Lineage.Kept P (jointly P b) t 0 addr e
  single : ∀ C, candidate P C → tally C≤b → Lineage.Kept P (allowed C) t 0 addr e

theorem edge (codec : Stop.Codec P) (fit : NativeFits P.w t m addr)
    (low : t<P.d) (next : y.state≠P.D.toTM.qhalt) (move : P.D.toTM.step z=some y)
    (input : z.input.cells=P.cfg.input.cells) (head : viewMeta z=m)
    (values : ∀ i, v i=viewCell z (extendAddr m addr i)) (all : facts P (jointly P b) t m addr v) :
    ∃ e, Edge P t b z y e := by
  subst m
  have cons : Consistent (extendAddr (viewMeta z) addr) v := by
    intro i j h
    rw [values,values,h]
  obtain ⟨_,hdr,update⟩ := exactLocalStep move input
  have w : v (.inr false)=(z.work 0).read := values _
  have o : v (.inr true)=z.output.read := values _
  have header : Staged.after P (viewMeta z) v=viewMeta y := by
    rw [Staged.after,NativeJoin.future,w,o]
    exact hdr.symm
  have letters (i : Fin 2) : Staged.contents P (viewMeta z) addr v i=viewCell y (addr i) := by
    rw [Staged.contents,w,o,values]
    exact (update (addr i)).symm
  obtain ⟨r,len,dec⟩ := Stop.spell codec v fit
  have pos : r∈Stop.positive P := by
    refine ⟨len,?_⟩
    rw [Stop.interior,dec]
    change (Staged.after P (viewMeta z) v).state≠P.D.toTM.qhalt
    rw [header]
    exact next
  have act : Staged.active P t (viewMeta z) addr v :=
    ⟨low,P.D.toTM.state_ne_qhalt_of_step move,(distinctB_correct _).mpr distinct,
      (consistentB_correct _ _).mpr cons⟩
  refine ⟨⟨r,viewMeta z,v⟩,move,rfl,values,header,letters,all,
    ⟨pos,dec,act,premises (S:=jointly P b) all⟩,fun C ok price => ?_⟩
  have one : facts P (allowed C) t (viewMeta z) addr v :=
    fun _ _ h => all _ _ h C ok price
  exact ⟨pos,dec,act,premises one⟩

variable {j Z H i : ℕ} (M : TM j) (x : Qualified (sourceMachine M)) (g : ℕ → Γ)

theorem observed (sign : Bool) (u : ℕ) (init : g 0=Γ.start) (k : Tickets.Slot) :
    old ((family (sourceMachine M)).packet x) (g u) k =
      viewCell (SweepPath.frame M x sign g u) (extendAddr (metaAt (sourceMachine M)
        (SweepReal.ctrl M sign) u) addr k) := by
  cases k with
  | inl n =>
    fin_cases n
    · exact init.symm
    exact (Tape.StartInvariant.init_ofBool ((family (sourceMachine M)).packet x)).1.symm
  | inr c =>
    cases c
    · rfl
    exact (SweepPath.read M x sign g u).symm

theorem consecutive (tape : TapeChoice (sourceMachine M) (SweepReal.ctrl M true) x Z H b g)
    (wide : Time.ready (j+2) (sourceMachine M)≤length (sourceMachine M) x)
    (deadline : Z<(packet (sourceMachine M) x).d) (clock : H≤Z) (small : i+1≤H) :
    ∃ e, Edge (packet (sourceMachine M) x) (Z-(i+1)) b
      (SweepPath.frame M x true g (i+1)) (SweepPath.frame M x true g i) e := by
  have move := SweepPath.step M x true g i (fun h => Nat.succ_ne_zero _ ((tape.marks _ small).mp h))
  exact edge (Own.legal _ x).1 (fits _ _ x wide deadline (small.trans clock))
    ((Nat.sub_le ..).trans_lt deadline) (SweepReal.live M true) move rfl
    (SweepPath.meta M x true g _) (observed M x g true _ ((tape.marks _ (Nat.zero_le _)).mpr rfl))
    (tape.together _ small)

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.edge
#print axioms CoastlineQ.Own.Sweep.observed
#print axioms CoastlineQ.Own.Sweep.consecutive
