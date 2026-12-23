import PNPBlueprint.SingleClockPackedReplay

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM
open Complexity.NTM.SingleTape

def verdictAddr (k : Nat) : Nat := 3*k+2

theorem verdictAddr_eq (k : Nat) : verdictAddr k = symCell (k+1) 1 (Fin.last k) := by
  simp [verdictAddr,symCell]; omega

private def vRem (k rem : Nat) : Fin (3*k+3) :=
  ⟨rem % (3*k+3),Nat.mod_lt _ (by omega)⟩

/-- Honest finalizer: read the two fixed packed symbol cells; use finite
control to remember the read symbols; rewind only the short packet output;
then overwrite exactly its first physical cell with the decision bit. -/
def writePackedVerdictTM (k : Nat) : TM 1 where
  Q := Fin 6 × Fin (3*k+3) × Γ × Bool
  qstart := (0,0,Γ.blank,false)
  qhalt := (5,0,Γ.blank,false)
  δ := fun (p,r,a,b) i w o =>
    let wr := fun j => readBackWrite (w j)
    let wi := fun j => idleDir (w j)
    let oi := idleDir o
    let ii := idleDir i
    if p = 0 then
      ((1,vRem k (if w 0 = Γ.start then 3*k+1 else 3*k),Γ.blank,false),
        wr,readBackWrite o,ii,fun _ => .right,oi)
    else if p = 1 then
      if r.val = 0 then ((2,0,w 0,false),wr,readBackWrite o,ii,fun _ => .right,oi)
      else ((1,vRem k (r.val-1),Γ.blank,false),wr,readBackWrite o,ii,fun _ => .right,oi)
    else if p = 2 then
      ((3,0,Γ.blank,decide (decSymΓ a (w 0) = Γ.one)),wr,readBackWrite o,ii,wi,oi)
    else if p = 3 then
      ((if o = Γ.start then 4 else 3,0,Γ.blank,b),wr,readBackWrite o,ii,wi,moveLeftDir o)
    else
      ((5,0,Γ.blank,false),wr,Γw.ofBool b,ii,wi,oi)
  δ_right_of_start := by
    rintro ⟨p,r,a,b⟩ i w o
    by_cases h0 : p = 0
    · simp [h0, idleDir]
    by_cases h1 : p = 1
    · by_cases hr : r.val = 0 <;> simp [h0,h1,hr,idleDir]
    by_cases h2 : p = 2
    · simp [h0,h1,h2,idleDir]
    by_cases h3 : p = 3 <;>
      simp [h0,h1,h2,h3,idleDir,moveLeftDir]

def verdictCfg (k : Nat) (p : Fin 6) (r : Fin (3*k+3)) (a : Γ) (b : Bool)
    (inp work out : Tape) : Cfg 1 (writePackedVerdictTM k).Q :=
  ⟨(p,r,a,b),inp,fun _ => work,out⟩

private theorem verdict_park_idle (t : Tape) (h : t.read ≠ Γ.start) :
    t.writeAndMove (readBackWrite t.read).toΓ (idleDir t.read) = t := by
  rw [writeAndMove_readBack t h]
  simp [idleDir,h,Tape.move]

private theorem verdict_preserve (t : Tape) (h : t.StartInvariant) (d : Dir3) :
    t.writeAndMove (readBackWrite t.read).toΓ d = t.move d := by
  by_cases h0 : t.head = 0
  · simp [Tape.writeAndMove,Tape.write,h0]
  · exact writeAndMove_readBack t (h.2 t.head (by omega)) d

private theorem verdictStepRewind (k : Nat) (b : Bool) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.read ≠ Γ.start) (ho : out.StartInvariant) :
    (writePackedVerdictTM k).step (verdictCfg k 3 0 Γ.blank b inp work out) =
      some (verdictCfg k (if out.read = Γ.start then 4 else 3) 0 Γ.blank b inp work
        (out.move (moveLeftDir out.read))) := by
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  have hwo := verdict_park_idle work hw
  have hoo := verdict_preserve out ho (moveLeftDir out.read)
  simp only [Γw.toΓ] at hwo hoo
  simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,hin,hwo,hoo]

private theorem verdictStepWrite (k : Nat) (b : Bool) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    (writePackedVerdictTM k).step (verdictCfg k 4 0 Γ.blank b inp work out) =
      some (verdictCfg k 5 0 Γ.blank false inp work (out.write (Γ.ofBool b))) := by
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  have hwo := verdict_park_idle work hw
  simp only [Γw.toΓ] at hwo
  have hop : out.writeAndMove (Γ.ofBool b) (idleDir out.read) =
      out.write (Γ.ofBool b) := by simp [Tape.writeAndMove,idleDir,ho,Tape.move]
  cases b <;> simp [Γ.ofBool] at hop <;>
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.ofBool,Γ.ofBool,Γw.toΓ,hin,hwo,hop]

/-- If the two-cell reader has delivered b into finite control, the actual
rewind and write cost out.head+2 and set exactly physical output cell 1. -/
theorem packedVerdict_commit (k : Nat) (b : Bool) (inp work : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.read ≠ Γ.start) :
    ∀ h (out : Tape), out.head = h → out.StartInvariant →
    let f := {out with head := 1}.write (Γ.ofBool b)
    (writePackedVerdictTM k).reachesIn (h+2)
      (verdictCfg k 3 0 Γ.blank b inp work out)
      (verdictCfg k 5 0 Γ.blank false inp work f) ∧ f.cells 1 = Γ.ofBool b := by
  intro h
  induction h with
  | zero =>
      intro out hh ho
      have hread : out.read = Γ.start := by rw [Tape.read,hh]; exact ho.1
      have h1 := verdictStepRewind k b inp work out hi hw ho
      simp [hread,moveLeftDir] at h1
      have hs : (out.move .right).read ≠ Γ.start := (ho.move .right).2 _ (by simp [Tape.move])
      have h2 := verdictStepWrite k b inp work (out.move .right) hi hw hs
      have ht : out.move .right = {out with head := 1} := by simp [Tape.move,hh]
      rw [ht] at h1 h2
      exact ⟨.step h1 (.step h2 .zero), by simp [Tape.write]⟩
  | succ h ih =>
      intro out hh ho
      have hs : out.read ≠ Γ.start := ho.2 _ (by omega)
      have h1 := verdictStepRewind k b inp work out hi hw ho
      simp [hs,moveLeftDir] at h1
      have hhead : (out.move .left).head = h := by simp [Tape.move,hh]
      have ⟨hr,hb⟩ := ih (out.move .left) hhead (ho.move .left)
      have he : {out.move .left with head := 1} = {out with head := 1} :=
        Tape.ext rfl (Tape.move_cells out .left)
      rw [he] at hr hb
      exact ⟨.step h1 hr,hb⟩

private theorem verdictStepStart (k : Nat) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.StartInvariant) (ho : out.StartInvariant) :
    (writePackedVerdictTM k).step (verdictCfg k 0 0 Γ.blank false inp work out) =
      some (verdictCfg k 1 (vRem k (if work.read = Γ.start then 3*k+1 else 3*k))
        Γ.blank false inp (work.move .right) (out.move (idleDir out.read))) := by
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  have hwo := verdict_preserve work hw .right
  have hoo := verdict_preserve out ho (idleDir out.read)
  simp only [Γw.toΓ] at hwo hoo
  simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,hin,hwo,hoo]

private theorem verdictStepSeek (k r : Nat) (inp work out : Tape)
    (hr : r+1 < 3*k+3) (hi : inp.read ≠ Γ.start)
    (hw : work.StartInvariant) (ho : out.read ≠ Γ.start) :
    (writePackedVerdictTM k).step (verdictCfg k 1 (vRem k (r+1)) Γ.blank false inp work out) =
      some (verdictCfg k 1 (vRem k r) Γ.blank false inp (work.move .right) out) := by
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  have hwo := verdict_preserve work hw .right
  have hoo := verdict_park_idle out ho
  simp only [Γw.toΓ] at hwo hoo
  simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,hin,hwo,hoo,
    vRem, Nat.mod_eq_of_lt hr]

private theorem verdictSeek (k : Nat) (inp out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.read ≠ Γ.start) :
    ∀ r (work : Tape), r < 3*k+3 → work.StartInvariant →
      (writePackedVerdictTM k).reachesIn r
      (verdictCfg k 1 (vRem k r) Γ.blank false inp work out)
      (verdictCfg k 1 (vRem k 0) Γ.blank false inp {work with head := work.head+r} out) := by
  intro r
  induction r with
  | zero => intro work _ _; simpa using TM.reachesIn.zero
  | succ r ih =>
    intro work hr hw
    have hs := verdictStepSeek k r inp work out hr hi hw ho
    have hh := ih (work.move .right) (by omega) (hw.move .right)
    have ht : { work.move .right with head := (work.move .right).head + r } =
        {work with head := work.head + (r+1)} := by
      refine Tape.ext ?_ ?_
      · simp [Tape.move]; omega
      · exact Tape.move_cells work .right
    rw [ht] at hh
    exact .step hs hh

private theorem verdictFetch (k : Nat) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.StartInvariant) (ho : out.read ≠ Γ.start) :
    let w2 := work.move .right
    let b := decide (decSymΓ work.read w2.read = Γ.one)
    (writePackedVerdictTM k).reachesIn 2
      (verdictCfg k 1 (vRem k 0) Γ.blank false inp work out)
      (verdictCfg k 3 0 Γ.blank b inp w2 out) := by
  let w2 := work.move .right
  have hin : inp.move (idleDir inp.read) = inp := by simp [idleDir,hi,Tape.move]
  have hwo := verdict_preserve work hw .right
  have hoo := verdict_park_idle out ho
  have hread : w2.read ≠ Γ.start := (hw.move .right).2 _ (by simp [w2,Tape.move])
  have hwp := verdict_park_idle w2 hread
  simp only [Γw.toΓ] at hwo hoo hwp
  have hs : (writePackedVerdictTM k).step
      (verdictCfg k 1 (vRem k 0) Γ.blank false inp work out) =
      some (verdictCfg k 2 0 work.read false inp w2 out) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,vRem,Γw.toΓ,hin,hwo,hoo,w2]
  have ht : (writePackedVerdictTM k).step (verdictCfg k 2 0 work.read false inp w2 out) =
      some (verdictCfg k 3 0 Γ.blank (decide (decSymΓ work.read w2.read = Γ.one)) inp w2 out) := by
    simp [TM.step,writePackedVerdictTM,verdictCfg,Γw.toΓ,hin,hwp,hoo]
  exact .step hs (.step ht .zero)

/-- Full native two-cell readout and physical writeback, from the packed
macro-boundary's work head at 0 or 1. Output scan depends only on its
short replay excursion. -/
theorem packedVerdict_framed (k : Nat) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw0 : work.head ≤ 1)
    (hw : work.StartInvariant) (ho : out.StartInvariant) :
    ∃ t ≤ 3*k + out.head + 7, ∃ c,
      (writePackedVerdictTM k).reachesIn t
        (verdictCfg k 0 0 Γ.blank false inp work out) c ∧
      (writePackedVerdictTM k).halted c ∧ c.input = inp ∧
      (c.output.cells 1 = Γ.one ↔ packedVerdict (k := k) work = Γ.one) := by
  let r := if work.read = Γ.start then 3*k+1 else 3*k
  let o := out.move (idleDir out.read)
  let z := work.move .right
  let v := {z with head := z.head+r}
  let w := v.move .right
  have hor : o.read ≠ Γ.start := by
    have hp : 1 ≤ o.head := by
      by_cases hs : out.read = Γ.start
      · simp [o,idleDir,hs,Tape.move]
      · have h0 : out.head ≠ 0 := by
          intro h; apply hs; rw [Tape.read,h]; exact ho.1
        simp [o,idleDir,hs,Tape.move,h0]; omega
    exact (ho.move _).2 _ hp
  have hr : r < 3*k+3 := by unfold r; split <;> omega
  have hv : v.head = verdictAddr k := by
    have hc : work.read = Γ.start ↔ work.head = 0 :=
      ⟨fun h => by by_contra hn; exact (hw.2 _ (by omega)) h,
       fun h => by rw [Tape.read,h]; exact hw.1⟩
    by_cases hs : work.read = Γ.start
    · simp [v,z,r,hs,hc.mp hs,verdictAddr,Tape.move]; omega
    · have h1 : work.head = 1 := by
        have h0 : work.head ≠ 0 := fun e => hs (hc.mpr e)
        omega
      simp [v,z,r,hs,h1,verdictAddr,Tape.move]; omega
  have hvSI : v.StartInvariant := hw
  have hwr : w.read ≠ Γ.start := (hvSI.move .right).2 _ (by simp [w,Tape.move])
  have hval : decSymΓ v.read w.read = packedVerdict (k := k) work := by
    unfold packedVerdict
    change decSymΓ (work.cells v.head) (work.cells (v.head+1)) = _
    rw [hv,verdictAddr_eq]
  let b := decide (packedVerdict (k := k) work = Γ.one)
  have h₀ := verdictStepStart k inp work out hi hw ho
  have h₁ := verdictSeek k inp o hi hor r z hr (hw.move .right)
  have h₂ := verdictFetch k inp v o hi hvSI hor
  dsimp only at h₂
  rw [hval] at h₂
  obtain ⟨h₃,hbit⟩ := packedVerdict_commit k b inp w hi hwr o.head o rfl (ho.move _)
  let c := verdictCfg k 5 0 Γ.blank false inp w ({o with head := 1}.write (Γ.ofBool b))
  have ht : (r + (2 + (o.head+2))) + 1 ≤ 3*k + out.head + 7 := by
    have hop : o.head ≤ out.head+1 := by
      dsimp [o,idleDir]; split <;> simp [Tape.move]
    have hr' : r ≤ 3*k+1 := by unfold r; split <;> omega
    omega
  refine ⟨_,ht,c,.step h₀ ((writePackedVerdictTM k).reachesIn_trans h₁
    ((writePackedVerdictTM k).reachesIn_trans h₂ h₃)),rfl,rfl,?_⟩
  change ({o with head := 1}.write (Γ.ofBool b)).cells 1 = Γ.one ↔ _
  rw [hbit]
  simp [b,Γ.ofBool]
  split <;> simp_all

theorem packedVerdict_framed_false_entry (k : Nat) (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw0 : work.head ≤ 1)
    (hw : work.StartInvariant) (ho : out.StartInvariant)
    (hno : packedVerdict (k:=k) work ≠ Γ.one) :
    ∃ t > 0, ∃ w o,
      (writePackedVerdictTM k).reachesIn t
        (verdictCfg k 0 0 Γ.blank false inp work out)
        (verdictCfg k 3 0 Γ.blank false inp w o) := by
  let r := if work.read = Γ.start then 3*k+1 else 3*k
  let o := out.move (idleDir out.read)
  let z := work.move .right
  let v := {z with head := z.head+r}
  let w := v.move .right
  have hor : o.read ≠ Γ.start := by
    have hp : 1 ≤ o.head := by
      by_cases hs : out.read = Γ.start
      · simp [o,idleDir,hs,Tape.move]
      · have h0 : out.head ≠ 0 := by
          intro h; apply hs; rw [Tape.read,h]; exact ho.1
        simp [o,idleDir,hs,Tape.move,h0]; omega
    exact (ho.move _).2 _ hp
  have hr : r < 3*k+3 := by unfold r; split <;> omega
  have hv : v.head = verdictAddr k := by
    have hc : work.read = Γ.start ↔ work.head = 0 :=
      ⟨fun h => by by_contra hn; exact (hw.2 _ (by omega)) h,
       fun h => by rw [Tape.read,h]; exact hw.1⟩
    by_cases hs : work.read = Γ.start
    · simp [v,z,r,hs,hc.mp hs,verdictAddr,Tape.move]; omega
    · have h1 : work.head = 1 := by
        have h0 : work.head ≠ 0 := fun e => hs (hc.mpr e)
        omega
      simp [v,z,r,hs,h1,verdictAddr,Tape.move]; omega
  have hvSI : v.StartInvariant := hw
  have hwr : w.read ≠ Γ.start := (hvSI.move .right).2 _ (by simp [w,Tape.move])
  have hval : decSymΓ v.read w.read = packedVerdict (k := k) work := by
    unfold packedVerdict
    change decSymΓ (work.cells v.head) (work.cells (v.head+1)) = _
    rw [hv,verdictAddr_eq]
  have h₀ := verdictStepStart k inp work out hi hw ho
  have h₁ := verdictSeek k inp o hi hor r z hr (hw.move .right)
  have h₂ := verdictFetch k inp v o hi hvSI hor
  dsimp only at h₂
  rw [hval] at h₂
  have hb : decide (packedVerdict (k:=k) work = Γ.one) = false := by simp [hno]
  rw [hb] at h₂
  exact ⟨(r+2)+1,by omega,w,o,
    .step h₀ ((writePackedVerdictTM k).reachesIn_trans h₁ h₂)⟩

#print axioms packedVerdict_framed
#print axioms packedVerdict_commit
end PNPBlueprint.FixedAlternation
