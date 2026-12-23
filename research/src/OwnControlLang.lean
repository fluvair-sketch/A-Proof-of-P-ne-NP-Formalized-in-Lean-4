import OwnControlLangStep

/-! On the original self-packets the bounded bit computation starts
at the actual post-preparation checkpoint. Its bit agrees exactly with
reaching a non-ONE halt within the prescribed residual clock. -/
namespace CoastlineQ.Own.ControlLang
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

variable {D : TMDesc} {w t : ℕ} {c : Cfg 1 D.toTM.Q}

theorem stopped_iff (h : Fits D w t c) (wf : D.WF) :
    stopped w (encodeDesc D) (snapshot D w t c) ↔ D.toTM.halted c := by
  have halt : D.toTM.qhalt.val = D.qhalt := Nat.min_eq_left wf.qhalt_lt.le
  have small : D.qhalt < 2^w := wf.qhalt_lt.trans (Nat.pow_lt_pow_right (by decide) h.wide)
  rw [stopped,(snapshotFields D w t c).1,prefixWidth,nativeHaltLiteral_exact,
    leftPad_toBits _ (by rw [Nat.length_toBits];exact h.wide.le),Nat.fromBits_toBits wf.qhalt_lt]
  change _ ↔ c.state=D.toTM.qhalt
  constructor
  · intro eq
    have n := congrArg Nat.fromBits eq
    rw [Nat.fromBits_toBits h.state,Nat.fromBits_toBits small] at n
    exact Fin.ext (n.trans halt.symm)
  · intro eq
    rw [eq,halt]

theorem unchanged {M : TM 1} {a b : Cfg 1 M.Q} (path : M.reachesIn t a b) :
    b.input.cells = a.input.cells := by
  induction path with
  | zero => rfl
  | step move _ ih => exact ih.trans (exactLocalStep move rfl).1

theorem blank_addresses (w : ℕ) : initialAddr (k:=slots w) w (blankRow w) = addr w := by
  have h := layout_at (w:=w) (List.replicate (2+5*w) false) [] (List.length_replicate)
  rwa [List.append_nil] at h

theorem blank_layout (w : ℕ) : ((blankRow w).drop (2+5*w)).take (slots w*(w+1))=layout w := by
  rw [blankRow,List.drop_left' List.length_replicate,List.take_of_length_le (layout_len w).le]

variable {j : ℕ} (A : TM j) (pad : ℕ)

abbrev desc (A : TM j) := encodeDesc (machine A)
abbrev total (A : TM j) (pad : ℕ) := (desc A ++ List.replicate pad false).length.bits
abbrev base (A : TM j) (pad : ℕ) := rawCompilerCheckpoint A (Shore.suffix pad)

theorem page : Shore.page A pad = pair (desc A) (total A pad) := rfl

private theorem initial_slot (w : ℕ) (i : Fin (slots w)) :
    virtualInitSlot w (desc A) (total A pad) (blankRow w) i.val =
      initialValueBits (viewCell (base A pad) (addr w i)) := by
  have eq : checkpointWritable (desc A) (Shore.suffix pad) (addr w) i =
      viewCell (base A pad) (addr w i) := checkpointWritable_exact A (Shore.suffix pad) _ _
  rw [←eq,←blank_addresses]
  simp only [virtualInitSlot,checkpointWritable,initialAddr,total,Shore.suffix]
  split <;> exact initWordBits_exact _ _

theorem start_exact (w : ℕ) (wide : (machine A).w<w) :
    start w (desc A) (total A pad) = snapshot (machine A) w 0 (base A pad) := by
  obtain ⟨low,phase⟩ := actualPhaseCanonical_checks A
  have bound : (actualMeteredPhaseWord (desc A)).length ≤ w := low.trans wide
  have state : Nat.fromBits (actualMeteredPhaseWord (desc A))=(base A pad).state.val := by
    exact phase.trans (congrArg Fin.val (rawCompiler_checkpoint_state A (Shore.suffix pad))).symm
  have vals : (List.range (slots w)).flatMap
      (virtualInitSlot w (desc A) (total A pad) (blankRow w)) = values w (viewCell (base A pad)) := by
    unfold values
    rw [rangeBlocks,rangeBlocks]
    apply congrArg List.flatten
    apply congrArg (List.ofFn (n:=slots w))
    funext i
    exact initial_slot A pad w i
  rw [start,virtualInitPayload,leftPad_toBits _ bound,state,blank_layout,vals]
  rfl

theorem width_ok (h : ℕ) : (machine A).w < span h (Shore.page A pad) := by
  have small : (machine A).w ≤ (desc A).length := Coast.Native.room _
  rw [span,page,pair_length]
  omega

theorem fit_run (h : ℕ) {t : ℕ} {d : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn t (base A pad) d) (time : t≤fuel h (Shore.page A pad)) :
    Fits (machine A) (span h (Shore.page A pad)) t d := by
  have ih := (machine A).toTM.input_head_reachesIn_bound path
  have wh := (machine A).toTM.work_head_reachesIn_bound path 0
  have oh := (machine A).toTM.output_head_reachesIn_bound path
  change d.input.head ≤ (desc A).length+1+t at ih
  change (d.work 0).head ≤ (total A pad).length+1+t at wh
  change d.output.head ≤ (Shore.page A pad).length+1+t at oh
  have size : (Shore.page A pad).length=2*(desc A).length+2+(total A pad).length :=
    pair_length _ _
  refine ⟨width_ok A pad h,?_,?_,?_,?_⟩ <;> unfold span <;> omega

/-- Every partial simulation is either at the corresponding exact
time or frozen at a genuine earlier halt. The clamping is inactive. -/
theorem synchronized (h : ℕ) (n : ℕ) (cap : n≤fuel h (Shore.page A pad)) :
    ∃ t≤n, ∃ d, (machine A).toTM.reachesIn t (base A pad) d ∧
      (t=n ∨ (machine A).toTM.halted d) ∧
      (next h)^[n] (boot h (Shore.page A pad)) =
        pair (Shore.page A pad) (snapshot (machine A) (span h (Shore.page A pad)) t d) := by
  let x := Shore.page A pad
  let w := span h x
  have first : pairFst x = desc A := pairFst_pair _ _
  have second : pairSnd x = total A pad := pairSnd_pair _ _
  have wf : (machine A).WF := TM.descOfTM_wf _
  induction n with
  | zero =>
    refine ⟨0,le_rfl,_,.zero,.inl rfl,?_⟩
    change boot h x = pair x (snapshot (machine A) w 0 (base A pad))
    rw [boot,first,second,start_exact A pad _ (width_ok A pad h)]
    exact congrArg (pair x) (List.take_of_length_le (snapshot_len (machine A) w 0 (base A pad)).le)
  | succ n ih =>
    obtain ⟨t,le,d,path,atTime,eq⟩ := ih (by omega)
    have fit := fit_run A pad h path (by omega)
    have trans : (next h)^[n+1] (boot h x) =
        pair x ((update w (desc A) (total A pad) (snapshot (machine A) w t d)).take (width w)) := by
      change (next h)^[n] (boot h x) = pair x (snapshot (machine A) w t d) at eq
      rw [Function.iterate_succ_apply',eq]
      simp only [next,pairFst_pair,pairSnd_pair,first,second]
      rfl
    have test : stopped w (desc A) (snapshot (machine A) w t d) ↔ (machine A).toTM.halted d :=
      stopped_iff fit wf
    by_cases halt : (machine A).toTM.halted d
    · refine ⟨t,by omega,d,path,.inr halt,?_⟩
      rw [update,ite_eq_left (test.mpr halt),List.take_of_length_le (snapshot_len _ _ _ _).le] at trans
      exact trans
    have current := atTime.resolve_right halt
    subst t
    obtain ⟨u,step⟩ : ∃ u, (machine A).toTM.step d=some u := by
      rw [TM.step,ite_eq_right halt]
      exact ⟨_,rfl⟩
    refine ⟨n+1,le_rfl,u,TM.reachesIn_snoc path step,.inl rfl,?_⟩
    have inp : d.input.cells=(Tape.init ((desc A ++ List.replicate pad false).map Γ.ofBool)).cells :=
      unchanged path
    have read : advance w (desc A) (total A pad) (snapshot (machine A) w n d) =
        snapshot (machine A) w (n+1) u := advance_exact fit wf pad inp step
    rw [update,ite_eq_right (mt test.mp halt),read,List.take_of_length_le (snapshot_len _ _ _ _).le] at trans
    exact trans

theorem page_iff (h : ℕ) {j : ℕ} (A : TM j) (pad : ℕ) :
    Shore.page A pad ∈ R h ↔
    ∃ T ≤ (Shore.page A pad).length^h, ∃ d,
      (machine A).toTM.reachesIn T (rawCompilerCheckpoint A (Shore.suffix pad)) d ∧
      (machine A).toTM.halted d ∧ d.output.cells 1 ≠ Γ.one := by
  let x := Shore.page A pad
  let w := span h x
  obtain ⟨t,le,d,path,atTime,eq⟩ := synchronized A pad h (fuel h x) le_rfl
  have fit := fit_run A pad h path le
  have bits : result h x = snapshot (machine A) w t d := by
    change (next h)^[fuel h x] (boot h x) = pair x (snapshot (machine A) w t d) at eq
    rw [result,eq,pairSnd_pair]
  have pos : 1 < w := by unfold w span;omega
  have test : stopped w (desc A) (snapshot (machine A) w t d) ↔ (machine A).toTM.halted d :=
    stopped_iff fit (TM.descOfTM_wf _)
  have digit (s : Γ) : initialValueBits s ≠ [false,true] ↔ s ≠ Γ.one := by
    cases s <;> decide
  change stopped w (pairFst x) (result h x) ∧ fetch w (result h x) (w+1) ≠ [false,true] ↔ _
  rw [bits,show pairFst x=desc A from pairFst_pair _ _,test,output_cell _ _ _ _ pos,digit]
  constructor
  · exact fun ⟨endAt,no⟩ => ⟨t,le,d,path,endAt,no⟩
  · rintro ⟨T,cost,f,reach,halt,no⟩
    have early := (machine A).toTM.reachesIn_le_halt path reach halt
    have back : T≤t := by
      rcases atTime with time|done
      · exact cost.trans_eq time.symm
      · exact (machine A).toTM.reachesIn_le_halt reach path done
    have same := le_antisymm early back
    subst T
    obtain rfl := TM.reachesIn_right_unique path reach
    exact ⟨halt,no⟩

end
end CoastlineQ.Own.ControlLang
#print axioms CoastlineQ.Own.ControlLang.start_exact
#print axioms CoastlineQ.Own.ControlLang.synchronized
#print axioms CoastlineQ.Own.ControlLang.page_iff
