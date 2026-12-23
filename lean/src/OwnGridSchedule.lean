import OwnGrid

/-! Read every interval from the shared clock, diagonal and head tables.
The full-width bounds appear once at the front of the schedule. The
rightward diagonal is decoded only under that work-head bound. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Calc)
open scoped Classical
noncomputable section

variable {D : TMDesc} {w b p R u s : ℕ} {C : RawCircuit} {F : Motion.Model D.toTM}

private theorem clock_ge (g : Shared D w b p R C) (n : ℕ) (h : n < cap b) :
    Calc (Bus.panel D w) C 3 (fun x => n ≤ x.t) := by
  cases n with
  | zero =>
    apply (Bus.constant _ _ True).adjust (by decide)
    simp
  | succ n =>
    apply (g.clock.le_two n ((Nat.lt_succ_self _).trans h)).neg.adjust le_rfl
    intro x
    omega

private theorem phase_table (g : Shared D w b p R C) (F : Motion.Model D.toTM)
    (start : u ≤ 2^b) (time : s < 2^(b+b)) (q : D.toTM.Q) :
    Calc (Bus.panel D w) C (Motion.phaseCost D u p) (Motion.phaseMatch F w u p s q) := by
  have pre := Bus.all (P := fun i (x : Reading D w) =>
      x.t = s+i → F.color x.m.state = F.predict^[i] q)
    (List.range u) (fun i hi => (g.clock.eq_one (s+i)
      (lt_cap time ((List.mem_range.mp hi).le.trans start))).imp (Motion.color g.common F _))
  have post := Bus.all (P := fun i (x : Reading D w) =>
      x.t%p = i → F.color x.m.state = F.predict^[Motion.phase u p s i] q)
    (List.range p) (fun i hi => (g.common.residue i (List.mem_range.mp hi)).calc.imp
      (Motion.color g.common F _))
  apply (pre.and ((clock_ge g (s+u) (lt_cap time start)).imp post)).adjust
  · rw [List.length_range,List.length_range]
    unfold Motion.phaseCost
    ring_nf
    omega
  intro x
  simp only [Motion.phaseMatch,Motion.shortTime,Nat.mod_eq_of_lt x.bound.1]

private def track (b : ℕ) (d : Dir3) (s a t h : ℕ) :=
  match d with
  | .left => t+h = s+a
  | .right => diagonal b t h = s + (2^b-1-a)
  | .stay => h = a

private theorem track_eq {a t h : ℕ} (d : Dir3) (ha : a < 2^b) (hh : h < 2^b) :
    track b d s a t h ↔ Motion.offset d s a t h := by
  cases d <;> simp only [track, Motion.offset, diagonal, Nat.mod_eq_of_lt hh] <;> omega

private theorem track_gate (g : Shared D w b p R C) (d : Dir3) (time : s < 2^(b+b))
    (small : R < 2^b) {a : ℕ} (ha : a ≤ R) :
    Calc (Bus.panel D w) C 1 (fun x => track b d s a x.t x.m.workHead) := by
  cases d with
  | left => exact g.sum.eq_one (s+a) (lt_cap time (ha.trans small.le))
  | right => exact g.diff.eq_one (s+(2^b-1-a)) (lt_cap time (by omega))
  | stay => exact (g.work a ha).calc.raise (by decide)

private def entry (F : Motion.Model D.toTM) (b u p : ℕ) (e : Motion.Window)
    (z : Meta D.toTM.Q) (x : Reading D w) :=
  Motion.During e x.t →
    Motion.phaseMatch F w u p e.lo (F.color z.state) x ∧
    x.m.inputHead = z.inputHead ∧ x.m.outHead = z.outHead ∧
    track b (F.dir z.state) e.lo z.workHead x.t x.m.workHead

private theorem entry_gate (g : Shared D w b p R C) (F : Motion.Model D.toTM)
    (start : u ≤ 2^b) (small : R < 2^b) (e : Motion.Window) (z : Meta D.toTM.Q)
    (sorted : e.lo ≤ e.hi) (time : e.hi < 2^(b+b)) (room : metaAtMost R z) :
    Calc (Bus.panel D w) C (Motion.phaseCost D u p + 49) (entry F b u p e z) := by
  have lo := sorted.trans_lt time
  have phase := phase_table g F start lo (F.color z.state)
  have loc := track_gate g (F.dir z.state) lo small room.2.1
  have inp := (g.inp _ room.1).calc
  have out := (g.out _ room.2.2).calc
  exact ((range g sorted time).imp (phase.and (inp.and (out.and loc)))).raise (by omega)

private theorem entry_eq (period : Motion.Repeats F.predict u p) (small : R < 2^b)
    (e : Motion.Window) (z : Meta D.toTM.Q) (x : Reading D w)
    (room : metaAtMost R z) (valid : metaAtMost R x.m) :
    entry F b u p e z x ↔ Motion.observe F w u p e z x := by
  have fit : metaAtMost (2^w-1) x.m :=
    ⟨Nat.le_sub_one_of_lt x.bound.2.1, Nat.le_sub_one_of_lt x.bound.2.2.1,
      Nat.le_sub_one_of_lt x.bound.2.2.2.1⟩
  rw [Motion.read_one period e z x x.bound.1 fit]
  unfold entry
  apply imp_congr_ctx Iff.rfl
  intro now
  unfold Motion.phaseMatch Motion.shortTime Motion.line
  rw [Nat.mod_eq_of_lt x.bound.1, period.decode now.1,
    track_eq _ (room.2.1.trans_lt small) (valid.2.1.trans_lt small)]

theorem write_schedule (g : Shared D w b p R C) (period : Motion.Repeats F.predict u p)
    (T : ℕ) (time : T < 2^(b+b)) (small : R < 2^b) (start : u ≤ 2^b)
    (c : Cfg 1 D.toTM.Q) (E : List Motion.Window)
    (well : ∀ e∈E, e.lo ≤ e.hi ∧ e.hi ≤ T) (heads : Motion.radius D.toTM c T R) :
    Bus.Calc (Bus.panel D w) C (40*(w+1)+(Motion.phaseCost D u p+50)*E.length)
      (Motion.schedule F c T R w u p E) := by
  have room (e : Motion.Window) (m : e∈E) : metaAtMost R (Motion.ctrl D.toTM c e.lo) :=
    heads _ ((well e m).1.trans (well e m).2)
  have times := Bus.below (Bus.time (D := D) g.common.top) (T+1)
  have inp := Bus.below (Bus.inp (D := D) g.common.top) (R+1)
  have mid := Bus.below (Bus.work (D := D) g.common.top) (R+1)
  have out := Bus.below (Bus.out (D := D) g.common.top) (R+1)
  have entries := Bus.all (P := fun e => entry (w := w) F b u p e (Motion.ctrl D.toTM c e.lo))
    E (fun e m => entry_gate g F start small e _ (well e m).1 ((well e m).2.trans_lt time)
      (room e m))
  apply (times.and ((inp.and (mid.and out)).and entries)).adjust
  · rw [show Motion.phaseCost D u p+49+1 = Motion.phaseCost D u p+50 by rfl]
    omega
  intro x
  simp only [Motion.schedule,Bus.first,Bus.inNo,Bus.workNo,Bus.outNo,Nat.lt_succ_iff]
  constructor
  · rintro ⟨t,h,rows⟩
    exact ⟨t,h,fun e m => (entry_eq period small e _ x (room e m) h).mp (rows e m)⟩
  rintro ⟨t,h,rows⟩
  exact ⟨t,h,fun e m => (entry_eq period small e _ x (room e m) h).mpr (rows e m)⟩

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.write_schedule
