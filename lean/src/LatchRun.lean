import LatchPrice

/-! Qualitative alternative for every real machine at the public
test. The measured run receives just z. Computing the fixed request
and using any program to answer it may all happen on that run.
Only the obligation on the indicated finite rectangle is needed. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Fence (Row panel)
variable {g : W → W} {D : Gate} {m : ℕ} {u v' : Row m}

open PNP.ClockBridge PNP.TriangleSimulation
open Elevator.Horizontal (stopped)
variable {n : ℕ} {M : TM n} {T : ℕ → ℕ}

structure ErrorAt (g : W → W) (D : Gate) (z : W) : Prop where
  wrong : missed D z
  real : ∀ d, let x := emit d z
    ThreeSAT.Witness x (payload (key z)) ∧ candidate x (key z) ∧
    key z∈discarded x (g x) (D z) ∧ 3≤price x (g x) (D z) ∧
    ¬exactSecond x (g x) (D z) ∧
    repair D z (key z)=D z (key z) ∧
    sound x (g x) (repair D z) ∧ discarded x (g x) (repair D z)={key z} ∧
    price x (g x) (repair D z)=3 ∧
    Top.signed x (g x) (repair D z)=0 ∧ B2.links (Top.loop x (g x) (repair D z)) 1 ∧
    B2.coloured (price x (g x) (repair D z):ℤ)

theorem witnessed (b : ∀ y, Built y (g y)) (s : reliable g D) (h : missed D z) :
    ErrorAt g D z := by
  refine ⟨h,fun d => ?_⟩
  let x := emit d z
  have w := port h.1.1 d
  have p := (mistake (D:=D) (b x) h.1.1).mp h
  have c : 3≤price x (g x) (D z) := (Turn.folded (d:=D z) (b x)).2.2.2.1.mpr ⟨_,p⟩
  have n : ¬exactSecond x (g x) (D z) := by
    intro e
    have j := ((Plain.tight (b x) _).mpr ((Register.characterization _ _ _).mp e)).2
    omega
  obtain ⟨u,f,r⟩ := pin (b x) D
  rw [ite_eq_left h] at f r
  obtain ⟨l,k,_⟩ := Top.pair (b x) u
  rw [f,Finset.card_singleton] at k
  exact ⟨w.2.2.1,w.2.1,p,c,n,kept b s h.1.1,u,f,r,l,k,by
    change B2.coloured (price x (g x) (repair D z):ℤ)
    rw [r,B2.fox_test];decide⟩

def answers (M : TM n) (D : Gate) (m : ℕ) :=
  ∀ u v : Row m, let z := panel u v
    ∃ (c : Cfg n M.Q) (t : ℕ), M.reachesIn t (M.initCfg z) c ∧ M.halted c ∧
      c.output.cells 1=Γ.ofBool (D z (key z))
theorem real_table (t : M.DecidesInTime (query D) T) (m : ℕ) : answers M D m := by
  intro u v
  obtain ⟨c,j,_,h,g,l,r⟩ := t (panel u v)
  refine ⟨c,j,h,g,?_⟩
  cases e : D (panel u v) (key (panel u v))
  · exact r (fun p => Bool.false_ne_true (e.symm.trans p))
  exact l e

theorem panel_test (l : 0<m) (u v : Row m) : split (panel u v) ↔ u=v :=
  (global _).trans (Fence.verdict l u v)
def fault (g : W → W) (D : Gate) (m : ℕ) :=
  ∃ u v : Row m, u≠v ∧ ErrorAt g D (panel u v)

theorem passage (b : ∀ y, Built y (g y)) (s : reliable g D) (l : 0<m)
    (p : answers M D m) (f : ¬fault g D m) : Fence.solves M m := by
  intro u v
  obtain ⟨c,j,t,h,r⟩ := p u v
  refine ⟨c,j,t,h,r.trans (congrArg Γ.ofBool (Bool.eq_iff_iff.mpr ?_))⟩
  rw [decide_eq_true_iff]
  refine ⟨fun e => Classical.byContradiction (fun n => ?_),fun u => (obliged b s
    ((panel_test l _ _).mpr u)).2⟩
  exact f ⟨u,v,n,witnessed b s ⟨⟨Flags.entry _,e⟩,mt (panel_test l u v).mp n⟩⟩

theorem alternative :
    ∃ a : ∀ m, Row m, ∀ n (M : TM n), ∃ K, ∀ m≥K, ∀ g D, (∀ y, Built y (g y)) →
      reliable g D → answers M D m → fault g D m ∨ Fence.required M (a m) := by
  obtain ⟨a,h⟩ := Fence.demanding
  refine ⟨a,fun n M => ?_⟩
  obtain ⟨k,r⟩ := h n M
  exact ⟨k+1,fun m l _ _ b s p => or_iff_not_imp_left.mpr
    (fun f => r m (by omega) (passage b s (by omega) p f))⟩

theorem forced_miss (b : ∀ y, Built y (g y)) (s : reliable g D)
    (t : M.DecidesInTime (query D) T)
    (thin : ∀ k, ∃ m≥k, ∀ u : Row m, ∃ j, stopped M (panel u u) j ∧
      (Multiple.constant M+1)*Fence.areaAt M (panel u u) j≤14*m^2) :
    ∀ k, ∃ m≥k, fault g D m := by
  intro k
  obtain ⟨a,h⟩ := alternative
  obtain ⟨l,p⟩ := h n M
  obtain ⟨m,r,speed⟩ := thin (k+l)
  refine ⟨m,by omega,?_⟩
  rcases p m (by omega) g D b s (real_table t m) with v|v
  · exact v
  obtain ⟨j,t,h⟩ := speed (a m)
  exact ((v j t).1.not_ge h).elim
end
end KnotRoundTrip.Next.Latch
