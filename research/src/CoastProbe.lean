import CoastSound
import CoastEncode
import Complexitylib.Models.TuringMachine.UTM.Internal.Terminated

/-! Probe a well-formed literal descriptor, with no compiler-image
hypothesis. During an ordinary initial run the state stays at start,
whereas a virtual initial input head after the description sees a
blank. No transition ever reads the old problem after compression. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}
open Complexity.TM.UTMBody
open TMDesc

def Park (tm : TM 1) :=
  tm.qstart≠tm.qhalt ∧
  ∀ g : Γ, g≠Γ.blank → ∀ b : Fin 1 → Γ, ∀ o : Γ,
    let v := tm.δ tm.qstart g b o
    v.1=tm.qstart ∧ (g≠Γ.start → v.2.2.2.1=Dir3.stay)
def steady (tm : TM 1) (x : Bits) (c : Cfg 1 tm.Q) :=
  c.state=tm.qstart ∧ c.input.cells=(tm.initCfg x).input.cells ∧ c.input.head≤1

theorem read_bit {tm : TM 1} {x : Bits} {c : Cfg 1 tm.Q}
    (p : steady tm x c) (e : x≠[]) :
    c.input.read≠Γ.blank ∧ (c.input.read=Γ.start → c.input.head=0) := by
  rcases p with ⟨_,k,l⟩
  rw [Tape.read,k]
  cases u : c.input.head with
  | zero => exact ⟨by intro t;contradiction,fun _ => rfl⟩
  | succ j =>
    obtain rfl : j=0 := by omega
    cases x with
    | nil => contradiction
    | cons a x => cases a <;> exact ⟨by intro t;contradiction,by intro t;contradiction⟩

theorem park_step {tm : TM 1} {x : Bits} {c : Cfg 1 tm.Q}
    (k : Park tm) (p : steady tm x c) (e : x≠[]) :
    ∃ v, tm.step c=some v ∧ steady tm x v := by
  have u := read_bit p e
  have h : c.state≠tm.qhalt := fun g => k.1 (p.1.symm.trans g)
  rw [TM.step,ite_eq_right h,p.1]
  have m := k.2 c.input.read u.1 (fun i => (c.work i).read) c.output.read
  refine ⟨_,rfl,m.1,(Tape.move_cells _ _).trans p.2.1,?_⟩
  change (c.input.move (tm.δ tm.qstart c.input.read
    (fun i => (c.work i).read) c.output.read).2.2.2.1).head≤1
  by_cases t : c.input.read=Γ.start
  · exact (Tape.head_move_le _ _).trans (by rw [u.2 t])
  rw [m.2 t];exact p.2.2

theorem at_start {tm : TM 1} {x : Bits} {c : Cfg 1 tm.Q}
    (k : Park tm) (p : steady tm x c) (e : x≠[]) (t : ℕ) :
    ∃ v, probeExact tm t c=some v ∧ v.state=tm.qstart := by
  induction t generalizing c with
  | zero => exact ⟨_,rfl,p.1⟩
  | succ t ih =>
    obtain ⟨v,q,h⟩ := park_step k p e
    rw [probeExact,q];exact ih h

theorem nonempty (raw : TMDesc) : encodeDesc raw≠[] := by
  have h : 0<(encodeDesc raw).length := by
    simp [encodeDesc,TMDesc.syms,List.flatMap_append,Γw.length_encode]
  exact List.ne_nil_of_length_pos h

theorem literal (h : raw.WF) (v : raw.entries≠[]) (p : Park raw.toTM) :
    TerminatedRegion (encodeDesc raw) ∧ ∀ n, ∃ c,
      probeExact raw.toTM n (raw.toTM.initCfg (encodeDesc raw))=some c ∧
      c.state=raw.toTM.qstart :=
  ⟨terminatedRegion_encodeDesc_plain h v,fun n =>
    at_start p ⟨rfl,rfl,Nat.zero_le 1⟩ (nonempty raw) n⟩
end
end KnotRoundTrip.Next.Coast.Native
