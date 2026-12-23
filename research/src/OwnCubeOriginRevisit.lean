import OwnCubeOriginLayout

/-! If the complete crossing memory coincides, the two real
runs read differing physical prefix bits after the first access
to the suffix. Both the earlier crossing and the return are
charged at the actual one-tape input speed. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Feedback.Native (pack chooses)
open Needle (sim Probe Memory offset)
namespace Pairs
variable {p z : Bits} {n k s t u : ℕ} {T : Finset Bits} {F : Bits → Bits}
    {M : TM k} {U : ℕ → ℕ}

def Read (M : TM k) (p z : Bits) (s l : ℕ) :=
  ∃ cf, M.reachesIn s (M.initCfg (pair p z)) cf ∧ cf.state≠M.qhalt ∧
    cf.input.head=2*p.length+3+l

theorem real_read (run : M.ComputesInTime F U) (live : (sim M p).answer z s=none)
    (pos : 0<(sim M p).ask ((sim M p).state z s)) :
    Read M p z s ((sim M p).ask ((sim M p).state z s)) := by
  obtain ⟨v,t,_,r,h,o⟩ := run (pair p z)
  have endAt := Needle.at_halt M p r h o
  have less : s<t := lt_of_not_ge fun ge => by
    rw [(sim M p).frozen endAt ge] at live
    contradiction
  obtain ⟨a,pre,_⟩ := TM.reachesIn_prefix_internal r less.le
  have active : a.state≠M.qhalt := fun eq => less.not_ge (M.reachesIn_le_halt r pre eq)
  refine ⟨a,pre,active,?_⟩
  rw [Needle.state_eq M p pre] at pos ⊢
  change 0<offset p a.input.head at pos
  change a.input.head=2*p.length+3+offset p a.input.head
  rw [offset,delimit_length] at pos ⊢
  omega

theorem go_back (M : TM k) (p z : Bits) (s t : ℕ) :
    ((sim M p).state z s).pos≤((sim M p).state z (s+t)).pos+t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have step (q : Memory M) : q.pos≤((sim M p).step z q).pos+1 := by
      rw [Probe.step]
      split
      · exact Nat.le_succ _
      have motion (d : Dir3) : q.pos≤Needle.movePos q.pos d+1 := by
        cases d <;> simp [Needle.movePos] <;> omega
      exact motion _
    have right := step ((sim M p).state z (s+t))
    change ((sim M p).state z s).pos≤
      ((sim M p).step z ((sim M p).state z (s+t))).pos+(t+1)
    omega

variable {P : Pairs p n} (C : Cut P T M) (x y : Input n) (i : Fin n)

include C in
theorem Cut.crossing (run : M.ComputesInTime F U) :
    2*p.length+3+border p n T≤C.clock x ∧
    ∃ l≥border p n T, Read M p (P.data x i T) (C.clock x) l := by
  obtain ⟨_,live,high⟩ := C.first x i
  have nz : 0<border p n T := by unfold border bodyStart;omega
  refine ⟨?_,_,high,real_read run live (nz.trans_le high)⟩
  have slow := Needle.speed M p (P.data x i T) (C.clock x)
  change border p n T≤offset p ((sim M p).state (P.data x i T) (C.clock x)).pos at high
  rw [offset,delimit_length] at high
  omega

def Revisit (C : Cut P T M) (x y : Input n) (i : Fin n) (r : ℕ) :=
  ∃ d l, 0<d ∧ bodyStart n T≤l ∧ l<bodyStart n T+r*Shore.width p ∧
    (P.data x i T)[l]?≠(P.data y i T)[l]? ∧ border p n T≤l+d ∧
    Read M p (P.data x i T) (C.clock x+d) l ∧ Read M p (P.data y i T) (C.clock y+d) l

theorem Cut.return_at (core : Core p T) (choice : chooses F) (run : M.ComputesInTime F U)
    (same : C.record x=C.record y) (diff : x i≠y i)
    {r : ℕ} (early : ∀ j, (P.data x i T)[j]?≠(P.data y i T)[j]? →
      j<bodyStart n T+r*Shore.width p) : Revisit C x y i r := by
  let X := P.data x i T
  let Y := P.data y i T
  have memory := (C.known x i).trans (same.trans (C.known y i).symm)
  obtain ⟨_,first⟩ := P.answer x i T run
  obtain ⟨_,last⟩ := P.answer y i T run
  obtain ⟨d,pos,_,_,twin,live,_,changed⟩ :=
    History.back (C.first x i) memory (fun _ hi => P.tail x y i core hi)
      first last (P.later_input x y i core choice diff)
  let l := (sim M p).ask ((sim M p).state X (C.clock x+d))
  have place : bodyStart n T≤l := (P.changed x y i core changed).1
  have nz : 0<l := lt_of_lt_of_le (by unfold bodyStart;omega) place
  refine ⟨d,l,pos,place,early _ changed,changed,?_,real_read run live nz,?_⟩
  · have drift := go_back M p X (C.clock x) d
    have start : border p n T≤offset p ((sim M p).state X (C.clock x)).pos := (C.first x i).2.2
    change border p n T≤offset p ((sim M p).state X (C.clock x+d)).pos+d
    rw [offset,delimit_length] at start ⊢
    omega
  have sameRead : l=(sim M p).ask ((sim M p).state Y (C.clock y+d)) :=
    congrArg (sim M p).ask twin
  have other : (sim M p).answer Y (C.clock y+d)=none := by
    rw [Probe.answer,←twin];exact live
  rw [sameRead]
  exact real_read run other (nz.trans_eq sameRead)

end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.real_read
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Cut.crossing
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.Cut.return_at
