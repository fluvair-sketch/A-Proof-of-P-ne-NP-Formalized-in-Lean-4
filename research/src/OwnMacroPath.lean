import OwnMacroPathTrace

/-! Concatenation of exact macro-steps at an arbitrary initial level.
The time budget adds all lengths. For the head bound we charge at
most one unit per completed virtual step and one physical segment. -/
namespace CoastlineQ.Own.MacroPath
open Complexity Complexity.TM Complexity.NTM.SingleTape
open KnotRoundTrip.Next.Coast.Native (metaAtMost viewMeta)
open Macro
open scoped Classical
noncomputable section

variable {k M t B : ℕ}

def duration (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | M, t+1 => macroLen k M + duration k (M+1) t

theorem positions (k M t : ℕ) :
    macroPos k M + duration k M t = macroPos k (M+t) := by
  induction t generalizing M with
  | zero => simp [duration]
  | succ t ih =>
    rw [duration,← Nat.add_assoc,← macroPos,ih,show M+1+t = M+(t+1) by omega]

theorem length_bound (k M t : ℕ) : duration k M t ≤ t * macroBound k (M+t) := by
  induction t generalizing M with
  | zero => simp [duration]
  | succ t ih =>
    have e := ih (M+1)
    rw [show M+1+t = M+(t+1) by omega] at e
    rw [duration,Nat.succ_mul,Nat.add_comm (t * macroBound k (M+(t+1)))]
    exact Nat.add_le_add ((macroLen_le_macroBound k M).trans (macroBound_mono (by omega))) e

/-- The one-macro charge is the only pricing input to this module. -/
def Price (N : NTM k) :=
  ∀ M (z : Physical N) (c : Cfg k N.Q), Corr N M z c → c.state ≠ N.qhalt →
    faults N z (macroLen k M) ≤ 256*(k+1)^2

theorem endpoint (N : NTM k) {z y : Physical N} {s : ℕ}
    (p : (NTM.singleTapeSim N).toTM.reachesIn s z y) : atStep N z s = y :=
  (frames (NTM.singleTapeSim N) z s).symm.trans (Elevator.Third.sim _ p)

theorem transport (N : NTM k) (hk : 1 ≤ k) (price : Price N)
    {z : Physical N} {c f : Cfg k N.Q} (hc : Corr N M z c)
    (p : N.toTM.reachesIn t c f) (room : metaAtMost B (viewMeta z)) :
    ∃ y, (NTM.singleTapeSim N).toTM.reachesIn (duration k M t) z y ∧
      Corr N (M+t) y f ∧
      Motion.changes (Predict.predictor N) z (duration k M t) ≤ t*(256*(k+1)^2) ∧
      Motion.radius (NTM.singleTapeSim N).toTM z (duration k M t) (B+t+macroBound k (M+t)) := by
  induction t generalizing M B c z with
  | zero =>
    obtain rfl := TM.reachesIn_zero_iff.mp p
    rw [duration]
    refine ⟨z,.zero,hc,by simp [Motion.changes],?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    have le : B ≤ B+0+macroBound k (M+0) := by omega
    exact ⟨room.1.trans le,room.2.1.trans le,room.2.2.trans le⟩
  | succ t ih =>
    obtain ⟨d,step,tail⟩ := TM.reachesIn_succ_iff.mp p
    obtain ⟨left,mid⟩ := physical_step hk hc step
    have space := boundary hc mid step room
    obtain ⟨y,right,finish,fee,rad⟩ := ih mid tail space
    rw [show M+1+t = M+(t+1) by omega] at finish rad
    rw [show B+1+t = B+(t+1) by omega] at rad
    have len : macroLen k M ≤ macroBound k (M+(t+1)) :=
      (macroLen_le_macroBound k M).trans (macroBound_mono (by omega))
    rw [duration]
    refine ⟨y,(NTM.singleTapeSim N).toTM.reachesIn_trans left right,finish,?_,
      join_radius left room (by omega) rad⟩
    have cost := (changes N z (macroLen k M)).trans_le
      (price M z c hc (TM.state_ne_qhalt_of_step step))
    let F := Predict.predictor N
    let a := macroLen k M
    let b := duration k (M+1) t
    have same : Motion.frame (NTM.singleTapeSim N).toTM z a = atStep N z a :=
      frames (NTM.singleTapeSim N) z a
    calc
      _ = Motion.changes F z a +
          Motion.changes F (Motion.frame (NTM.singleTapeSim N).toTM z a) b :=
        Motion.split F z a b
      _ = Motion.changes F z a + Motion.changes F (atStep N z a) b :=
        congrArg (fun q => Motion.changes F z a + Motion.changes F q b) same
      _ ≤ 256*(k+1)^2 + t*(256*(k+1)^2) := Nat.add_le_add cost fee
      _ = (t+1)*(256*(k+1)^2) := by rw [Nat.succ_mul t,Nat.add_comm]

theorem path (N : NTM k) (hk : 1 ≤ k) (price : Price N)
    {z : Physical N} {c f : Cfg k N.Q} (hc : Corr N M z c)
    (p : N.toTM.reachesIn t c f) (room : metaAtMost B (viewMeta z)) :
    ∃ s ≤ t*macroBound k (M+t), ∃ y, (NTM.singleTapeSim N).toTM.reachesIn s z y ∧
      Corr N (M+t) y f ∧ Motion.changes (Predict.predictor N) z s ≤ t*(256*(k+1)^2) ∧
      Motion.radius (NTM.singleTapeSim N).toTM z s (B+t+macroBound k (M+t)) :=
  ⟨duration k M t,length_bound k M t,transport N hk price hc p room⟩

theorem simulate (A : TM k) (hk : 1 ≤ k) (price : Price A.toNTM)
    {z : Physical A.toNTM} {c f : Cfg k A.Q} (hc : Corr A.toNTM M z c)
    (p : A.reachesIn t c f) (room : metaAtMost B (viewMeta z)) :
    ∃ s ≤ t*macroBound k (M+t), ∃ y, (NTM.singleTapeSim A.toNTM).toTM.reachesIn s z y ∧
      Corr A.toNTM (M+t) y f ∧
      Motion.changes (Predict.predictor A.toNTM) z s ≤ t*(256*(k+1)^2) ∧
      Motion.radius (NTM.singleTapeSim A.toNTM).toTM z s (B+t+macroBound k (M+t)) :=
  path A.toNTM hk price hc p room

/-- From an ordinary initial configuration the exact duration is the
library's macro position, with all three physical heads starting at 0. -/
theorem initial (A : TM k) (hk : 1 ≤ k) (price : Price A.toNTM)
    {x : List Bool} {f : Cfg k A.Q} (p : A.reachesIn t (A.initCfg x) f) :
    let L := (NTM.singleTapeSim A.toNTM).toTM
    ∃ y, L.reachesIn (macroPos k t) (L.initCfg x) y ∧ Corr A.toNTM t y f ∧
      Motion.changes (Predict.predictor A.toNTM) (L.initCfg x) (macroPos k t) ≤ t*(256*(k+1)^2) ∧
      Motion.radius L (L.initCfg x) (macroPos k t) (t+macroBound k t) := by
  have h := transport A.toNTM hk price (corr_init A.toNTM x) p (B := 0)
    ⟨le_rfl,le_rfl,le_rfl⟩
  have at_zero : duration k 0 t = macroPos k t := by
    simpa only [macroPos, Nat.zero_add] using positions k 0 t
  simp only [at_zero,Nat.zero_add] at h
  exact h

end
end CoastlineQ.Own.MacroPath
#print axioms CoastlineQ.Own.MacroPath.positions
#print axioms CoastlineQ.Own.MacroPath.endpoint
#print axioms CoastlineQ.Own.MacroPath.path
#print axioms CoastlineQ.Own.MacroPath.simulate
#print axioms CoastlineQ.Own.MacroPath.initial
