import PNPBlueprint.SingleClockStepDescScanFP

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

def nativeHaltLiteral (u : Nat) (desc : List Bool) : List Bool :=
  descBitPlane (slotSlice desc (2*(u+1)) (2*u)) u

theorem nativeHaltLiteral_mem_FP {U : List Bool → Nat} {desc : List Bool → List Bool}
    (hu : UnaryFn U) (hd : desc ∈ FP) :
    (fun z => nativeHaltLiteral (U z) (desc z)) ∈ FP :=
  descBitPlane_mem_FP hu (slotSlice_mem_FP hd
    ((UnaryFn.const 2).mul (hu.add (UnaryFn.const 1))) ((UnaryFn.const 2).mul hu))

private theorem nativeHalt_plane (xs : List Γw) :
    (xs.flatMap Γw.encode).length = 2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [List.flatMap_cons,Γw.length_encode,ih]; omega

theorem nativeHaltLiteral_exact (d : TMDesc) :
    nativeHaltLiteral d.w (encodeDesc d) = Nat.toBits d.w d.qhalt := by
  let p := (bitsToSyms (Nat.toBits d.w d.qstart) ++ [Γw.blank]).flatMap Γw.encode
  let b := Nat.toBits d.w d.qhalt
  let z := (bitsToSyms b).flatMap Γw.encode
  let s := ([Γw.blank] ++ (d.entries.flatMap fun e => e.syms d.w ++ [Γw.blank]) ++
    [Γw.blank]).flatMap Γw.encode
  have he : encodeDesc d = p ++ z ++ s := by
    simp [encodeDesc,TMDesc.syms,p,z,s,b,List.append_assoc,List.flatMap_append]
  have hp : p.length = 2*(d.w+1) := by
    simp only [p,nativeHalt_plane,List.length_append,bitsToSyms_length,Nat.length_toBits,
      List.length_cons,List.length_nil]
  have hz : z.length = 2*d.w := by simp only [z,b,nativeHalt_plane,bitsToSyms_length,Nat.length_toBits]
  unfold nativeHaltLiteral slotSlice
  rw [he,← hp,List.append_assoc,List.drop_left,← hz,List.take_left]
  change descBitPlane ((bitsToSyms b).flatMap Γw.encode) d.w = b
  have hb : b.length=d.w := Nat.length_toBits _ _
  rw [← hb,descBitPlane_encode]

def nativeBackLiteral (l : List Bool) : List Bool :=
  if l[0]?.getD false && l[1]?.getD false then Γw.blank.encode else l

theorem nativeBackLiteral_mem_FP {l : List Bool → List Bool} (hl : l ∈ FP) :
    (fun z => nativeBackLiteral (l z)) ∈ FP := by
  have h := (FPPred.getBit hl (UnaryFn.const 0)).and (FPPred.getBit hl (UnaryFn.const 1))
  apply mem_FP_of_eq (h.ite_mem_FP (constFn_mem_FP Γw.blank.encode) hl)
  intro z
  unfold nativeBackLiteral
  cases (l z)[0]?.getD false <;> cases (l z)[1]?.getD false <;> simp_all

theorem nativeBackLiteral_exact (g : Γ) :
    nativeBackLiteral g.encode = (TMDesc.readback g).encode := by
  cases g <;> rfl

def nativeDefaultLiteral (u : Nat) (desc reads : List Bool) : List Bool :=
  nativeHaltLiteral u desc ++ nativeBackLiteral (slotSlice reads 2 2) ++
    nativeBackLiteral (slotSlice reads 4 2) ++ Dir3.stay.encode ++
    Dir3.stay.encode ++ Dir3.stay.encode

theorem nativeDefaultLiteral_mem_FP {U : List Bool → Nat} {desc reads : List Bool → List Bool}
    (hu : UnaryFn U) (hd : desc ∈ FP) (hr : reads ∈ FP) :
    (fun z => nativeDefaultLiteral (U z) (desc z) (reads z)) ∈ FP := by
  have h1 := nativeBackLiteral_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 2) (UnaryFn.const 2))
  have h2 := nativeBackLiteral_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 4) (UnaryFn.const 2))
  have h3 := constFn_mem_FP Dir3.stay.encode
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (nativeHaltLiteral_mem_FP hu hd) h1) h2)
    h3) h3) h3

theorem nativeDefaultLiteral_exact (d : TMDesc) (si sw so : Γ) :
    nativeDefaultLiteral d.w (encodeDesc d) (si.encode++sw.encode++so.encode) =
      descActBits d.w (d.defaultAct sw so) := by
  have h1 : slotSlice (si.encode++sw.encode++so.encode) 2 2 = sw.encode := by
    unfold slotSlice
    rw [List.append_assoc, List.drop_left' (Γ.length_encode si), List.take_left' (Γ.length_encode sw)]
  have h2 : slotSlice (si.encode++sw.encode++so.encode) 4 2 = so.encode := by
    unfold slotSlice
    rw [List.drop_left' (by simp [Γ.length_encode]),List.take_of_length_le (Γ.length_encode so).le]
  rw [nativeDefaultLiteral,nativeHaltLiteral_exact,h1,h2,nativeBackLiteral_exact,nativeBackLiteral_exact]
  rfl

def stepTransitionActLiteral (w k u : Nat) (desc input row : List Bool) : List Bool :=
  let scan := stepScannedRule w k u desc input row
  if scan.length=0 then nativeDefaultLiteral u desc (stepReadTripleLiteral w k input row)
  else scan

theorem stepTransitionActLiteral_mem_FP {W K U : List Bool → Nat}
    {desc input row : List Bool → List Bool}
    (hw : UnaryFn W) (hk : UnaryFn K) (hu : UnaryFn U)
    (hd : desc ∈ FP) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepTransitionActLiteral (W z) (K z) (U z) (desc z) (input z) (row z)) ∈ FP := by
  have hscan := stepScannedRule_mem_FP hw hk hu hd hi hr
  exact (FPPred.eq (UnaryFn.length hscan) (UnaryFn.const 0)).ite_mem_FP
    (nativeDefaultLiteral_mem_FP hu hd (stepReadTripleLiteral_mem_FP hw hk hi hr)) hscan

theorem stepTransitionActLiteral_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    let si := (Tape.init (input.map Γ.ofBool)).cells m.inputHead
    let sw := v (.inr false)
    let so := v (.inr true)
    stepTransitionActLiteral w k D.w (encodeDesc D) input row =
      descActBits D.w (D.lookup m.state.val si sw so) := by
  dsimp only
  unfold stepTransitionActLiteral
  rw [stepScannedRule_exact _ _ _ _ _ _ hwu wf hs,
    stepReadTripleLiteral_exact _ _ _ _ _ _ hs]
  simp only [initialValueBits_encode]
  let si := (Tape.init (input.map Γ.ofBool)).cells m.inputHead
  let sw := v (.inr false)
  let so := v (.inr true)
  have hh : D.lookup m.state.val si sw so =
      (match D.entries.find? (canonicalLookupTest m.state.val si sw so) with
      | some e => e.act
      | none => D.defaultAct sw so) := rfl
  rw [hh]
  change (if (match D.entries.find? (canonicalLookupTest m.state.val si sw so) with
      | some e => descActBits D.w e.act | none => []).length=0
    then nativeDefaultLiteral D.w (encodeDesc D) (si.encode++sw.encode++so.encode)
    else _) = _
  cases D.entries.find? (canonicalLookupTest m.state.val si sw so) with
  | none => simp only [List.length_nil, ite_true]; exact nativeDefaultLiteral_exact D si sw so
  | some e => simp [descActBits,Nat.length_toBits,Γw.length_encode,Dir3.length_encode]


/-- The actual interpreted machine forces a right step at the immutable
start symbol, regardless of its table direction. -/
def stepMarkerDir (read dir : List Bool) : List Bool :=
  if read[0]?.getD false && read[1]?.getD false then Dir3.right.encode else dir

theorem stepMarkerDir_mem_FP {r d : List Bool → List Bool} (hr : r ∈ FP) (hd : d ∈ FP) :
    (fun z => stepMarkerDir (r z) (d z)) ∈ FP := by
  have h := (FPPred.getBit hr (UnaryFn.const 0)).and (FPPred.getBit hr (UnaryFn.const 1))
  apply mem_FP_of_eq (h.ite_mem_FP (constFn_mem_FP Dir3.right.encode) hd)
  intro z
  unfold stepMarkerDir
  cases (r z)[0]?.getD false <;> cases (r z)[1]?.getD false <;> simp_all

theorem stepMarkerDir_exact (r : Γ) (d : Dir3) :
    stepMarkerDir r.encode d.encode = (if r=Γ.start then Dir3.right else d).encode := by
  cases r <;> rfl

def nativeInterpretedAct (w u : Nat) (act reads : List Bool) : List Bool :=
  leftPad w (act.take u) ++ slotSlice act u 4 ++
    stepMarkerDir (slotSlice reads 0 2) (slotSlice act (u+4) 2) ++
    stepMarkerDir (slotSlice reads 2 2) (slotSlice act (u+6) 2) ++
    stepMarkerDir (slotSlice reads 4 2) (slotSlice act (u+8) 2)

theorem nativeInterpretedAct_mem_FP {W U : List Bool → Nat} {a r : List Bool → List Bool}
    (hw : UnaryFn W) (hu : UnaryFn U) (ha : a ∈ FP) (hr : r ∈ FP) :
    (fun z => nativeInterpretedAct (W z) (U z) (a z) (r z)) ∈ FP := by
  let two := UnaryFn.const 2
  have hi := stepMarkerDir_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 0) two)
    (slotSlice_mem_FP ha (hu.add (UnaryFn.const 4)) two)
  have hwk := stepMarkerDir_mem_FP (slotSlice_mem_FP hr two two)
    (slotSlice_mem_FP ha (hu.add (UnaryFn.const 6)) two)
  have ho := stepMarkerDir_mem_FP (slotSlice_mem_FP hr (UnaryFn.const 4) two)
    (slotSlice_mem_FP ha (hu.add (UnaryFn.const 8)) two)
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (leftPad_mem_FP hw (take_mem_FP ha hu))
      (slotSlice_mem_FP ha hu (UnaryFn.const 4))) hi) hwk) ho

private theorem stepField_after (pre x suf : List Bool) (o n : Nat)
    (h : pre.length = o) (hx : x.length=n) :
    slotSlice (pre++x++suf) o n = x := by
  unfold slotSlice
  rw [List.append_assoc,List.drop_left' h,List.take_left' hx]

theorem nativeInterpretedAct_exact (w u : Nat) (a : DescAct) (si sw so : Γ)
    (hwu : u≤w) (hfit : a.q' < 2^u) :
    nativeInterpretedAct w u (descActBits u a) (si.encode++sw.encode++so.encode) =
    Nat.toBits w a.q' ++ a.ww.encode ++ a.wo.encode ++
    (if si=Γ.start then Dir3.right else a.di).encode ++
    (if sw=Γ.start then Dir3.right else a.dw).encode ++
    (if so=Γ.start then Dir3.right else a.dOut).encode := by
  let q := Nat.toBits u a.q'
  let wr := a.ww.encode ++ a.wo.encode
  let tail := a.di.encode ++ a.dw.encode ++ a.dOut.encode
  have eq : descActBits u a = q++wr++tail := by simp [descActBits,q,wr,tail,List.append_assoc]
  have hq : q.length=u := Nat.length_toBits _ _
  have hwr : wr.length=4 := by simp [wr,Γw.length_encode]
  have hr0 : slotSlice (si.encode++sw.encode++so.encode) 0 2 = si.encode := by
    unfold slotSlice
    rw [List.drop_zero,List.append_assoc,List.take_left' (Γ.length_encode si)]
  have hr1 : slotSlice (si.encode++sw.encode++so.encode) 2 2 = sw.encode :=
    stepField_after _ _ _ _ _ (Γ.length_encode si) (Γ.length_encode sw)
  have hr2 : slotSlice (si.encode++sw.encode++so.encode) 4 2 = so.encode := by
    simpa using stepField_after (si.encode++sw.encode) so.encode [] 4 2
      (by simp [Γ.length_encode]) (Γ.length_encode so)
  have hd0 : slotSlice (descActBits u a) (u+4) 2 = a.di.encode := by
    have h : (q++wr).length = u+4 := by simp [hq,hwr]
    rw [eq]
    simpa only [tail,List.append_assoc] using
      stepField_after (q++wr) a.di.encode (a.dw.encode++a.dOut.encode)
        (u+4) 2 h (Dir3.length_encode a.di)
  have hd1 : slotSlice (descActBits u a) (u+6) 2 = a.dw.encode := by
    have h : (q++wr++a.di.encode).length = u+6 := by
      simp [hq,hwr,Dir3.length_encode]
    rw [eq]
    simpa only [tail,List.append_assoc] using
      stepField_after (q++wr++a.di.encode) a.dw.encode a.dOut.encode
        (u+6) 2 h (Dir3.length_encode a.dw)
  have hd2 : slotSlice (descActBits u a) (u+8) 2 = a.dOut.encode := by
    have h : (q++wr++a.di.encode++a.dw.encode).length = u+8 := by
      simp [hq,hwr,Dir3.length_encode]
    rw [eq]
    simpa only [tail,List.append_assoc,List.append_nil] using
      stepField_after (q++wr++a.di.encode++a.dw.encode) a.dOut.encode []
        (u+8) 2 h (Dir3.length_encode a.dOut)
  have ht : (q++wr++tail).take u = q := by rw [List.append_assoc,List.take_left' hq]
  unfold nativeInterpretedAct
  rw [hr0,hr1,hr2,hd0,hd1,hd2,stepMarkerDir_exact,stepMarkerDir_exact,stepMarkerDir_exact,eq,
    stepField_after _ _ _ _ _ hq hwr,ht,leftPad_toBits _ (by rw [hq]; exact hwu)]
  simp [q,Nat.fromBits_toBits hfit,wr,List.append_assoc]

theorem descLookup_target_fits (D : TMDesc) (wf : D.WF) (q : Nat) (si sw so : Γ) :
    (D.lookup q si sw so).q' < 2^D.w := by
  unfold TMDesc.lookup
  split
  · next e hs =>
    exact wf.entries_q'_lt e (List.mem_of_find?_eq_some hs)
  · exact wf.qhalt_lt

def stepInterpretedActLiteral (w k u : Nat) (desc input row : List Bool) :=
  nativeInterpretedAct w u (stepTransitionActLiteral w k u desc input row)
    (stepReadTripleLiteral w k input row)

theorem stepInterpretedActLiteral_mem_FP {W K U : List Bool → Nat}
    {desc input row : List Bool → List Bool} (hw : UnaryFn W) (hk : UnaryFn K)
    (hu : UnaryFn U) (hd : desc ∈ FP) (hi : input ∈ FP) (hr : row ∈ FP) :
    (fun z => stepInterpretedActLiteral (W z) (K z) (U z) (desc z) (input z) (row z)) ∈ FP :=
  nativeInterpretedAct_mem_FP hw hu (stepTransitionActLiteral_mem_FP hw hk hu hd hi hr)
    (stepReadTripleLiteral_mem_FP hw hk hi hr)

theorem stepInterpretedActLiteral_exact {k w t : Nat} (D : TMDesc) (input row : List Bool)
    (m : Meta D.toTM.Q) (a : Fin k → Writable) (v : Fin k ⊕ Bool → Γ)
    (hwu : D.w≤w) (wf : D.WF)
    (hs : decodeTrialBits w (nativeTrialDecodeState D) row = some (.closure t m a v)) :
    let si := (Tape.init (input.map Γ.ofBool)).cells m.inputHead
    let sw := v (.inr false)
    let so := v (.inr true)
    let r := D.toTM.δ m.state si (fun _ => sw) so
    stepInterpretedActLiteral w k D.w (encodeDesc D) input row =
      Nat.toBits w r.1.val ++ (r.2.1 0).encode ++ r.2.2.1.encode ++
      r.2.2.2.1.encode ++ (r.2.2.2.2.1 0).encode ++ r.2.2.2.2.2.encode := by
  dsimp only
  unfold stepInterpretedActLiteral
  rw [stepTransitionActLiteral_exact _ _ _ _ _ _ hwu wf hs,
    stepReadTripleLiteral_exact _ _ _ _ _ _ hs]
  simp only [initialValueBits_encode]
  rw [nativeInterpretedAct_exact _ _ _ _ _ _ hwu (descLookup_target_fits D wf _ _ _ _)]
  simp [TMDesc.toTM,Nat.min_eq_left (Nat.le_of_lt (descLookup_target_fits D wf _ _ _ _))]


#print axioms nativeHaltLiteral_exact
#print axioms nativeDefaultLiteral_exact
#print axioms stepTransitionActLiteral_mem_FP
#print axioms stepTransitionActLiteral_exact
#print axioms stepInterpretedActLiteral_mem_FP
#print axioms stepInterpretedActLiteral_exact
end PNPBlueprint.FixedAlternation.NativeSafety
