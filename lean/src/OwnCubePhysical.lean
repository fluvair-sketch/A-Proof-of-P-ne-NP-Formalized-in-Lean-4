import OwnCubeSignal
import OwnStrictPhysical

/-! The bit separating the two K15 evaluations is read by the
ordinary response machine. The two computations have identical
control, work and output at that step, and earlier input reads
are equal. The newly observed bit itself is different. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next Feedback.Native
open Port
open scoped Classical
noncomputable section

variable {E k : ℕ} {y : W} {R : W → W} {U : ℕ → ℕ} (b : Board E) (M : TM k)

theorem positive_site (i : Slot E) : 0<b.site i := by
  have pos : 0<(b.codes i).length := List.length_pos_iff.mpr (b.formed i).1
  have bit := (b.single i).2.1
  by_contra! fail
  rw [Nat.eq_zero_of_le_zero fail,RawCircuit.encode,NatCode.encode] at bit
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [e,List.replicate_succ] at bit
  change some true=some false at bit
  contradiction

theorem first (side : Middle b y) (audit : Crossing.contest R) (run : M.ComputesInTime R U)
    (i : Slot E) : ∃ t, Needle.FirstRead (Needle.skip M b.page) b.base
      (b.codes i).encode (b.site i) t := by
  let P := Needle.skip M b.page
  let D : Finset ℕ := {0}
  have unique : Set.InjOn (fun _ : ℕ => b.site i) ↑D := by
    intro u a v c _
    exact (Finset.mem_singleton.mp a).trans (Finset.mem_singleton.mp c).symm
  have family : Needle.Family D (fun _ => (b.codes i).encode) b.base (fun _ => b.site i) :=
    ⟨fun _ _ => (b.single i).2.2.2,unique⟩
  have tag : ∃ t, P.answer b.base t=some y := by
    have g := Needle.computes_at M b.page run b.base
    have trueRow : R (pair b.page b.base)=y := forced_answer b.valid audit side.extra
    rw [trueRow] at g
    exact ⟨_,g⟩
  have pos := Needle.computes_at M b.page run (b.codes i).encode
  rw [b.forced audit i] at pos
  exact Needle.strict_reads (P:=P) (target:=fun _ => b.row i) family
    (fun _ _ => ⟨_,pos⟩) tag (fun _ _ => side.outside i) (Finset.mem_singleton_self 0)

def InputAt (M : TM k) (b : Board E) (z : W) (d : ℕ) (u : Cfg k M.Q) :=
  M.reachesIn d (M.initCfg (pair b.page z)) u

structure Contact (M : TM k) (b : Board E) (y : W) (i : Slot E) (d : ℕ) : Prop where
  early : ∀ a<d, ∀ u v, InputAt M b b.base a u → InputAt M b (b.codes i).encode a v →
    Needle.project M u=Needle.project M v ∧ u.input.read=v.input.read ∧
    u.input.head≠2*b.page.length+3+b.site i ∧ v.input.head≠2*b.page.length+3+b.site i
  step : ∃ u v, InputAt M b b.base d u ∧ InputAt M b (b.codes i).encode d v ∧
    u.state≠M.qhalt ∧ v.state≠M.qhalt ∧ Needle.project M u=Needle.project M v ∧
    u.input.head=2*b.page.length+3+b.site i ∧ v.input.head=2*b.page.length+3+b.site i ∧
    u.input.read=Γ.one ∧ v.input.read=Γ.zero
  halt : ∃ tx tz, d<tx ∧ d<tz ∧ Needle.Ends M b.page b.base y tx ∧
    Needle.Ends M b.page (b.codes i).encode (b.row i) tz

theorem contact (side : Middle b y) (audit : Crossing.contest R) (run : M.ComputesInTime R U)
    (i : Slot E) : ∃ d, Contact M b y i d := by
  obtain ⟨a,g⟩ := first b M side audit run i
  obtain ⟨f,tx,_,rx,hx,ox⟩ := run (pair b.page b.base)
  obtain ⟨z,tz,_,rz,hz,oz⟩ := run (pair b.page (b.codes i).encode)
  have trueRow : R (pair b.page b.base)=y := forced_answer b.valid audit side.extra
  rw [trueRow] at ox
  rw [b.forced audit i] at oz
  have bit := b.single i
  obtain ⟨l,h,hit⟩ := Needle.physical M b.page (positive_site b i) bit.2.2.1 bit.2.1
    rx hx ox rz hz oz g
  exact ⟨_,fun _ less _ _ left right => Needle.earlier M b.page g less left right,
    hit,tx,tz,l,h,⟨f,rx,hx,ox⟩,z,rz,hz,oz⟩

theorem separate (side : Middle b y) (audit : Crossing.contest R) (run : M.ComputesInTime R U) :
    ∃ d : Slot E → ℕ, Function.Injective d ∧ ∀ i, Contact M b y i (d i) := by
  choose d h using contact b M side audit run
  refine ⟨d,fun i j eq => b.sites ?_,h⟩
  obtain ⟨u,_,a,_,_,_,_,left,_⟩ := (h i).step
  obtain ⟨v,_,c,_,_,_,_,right,_⟩ := (h j).step
  rw [eq] at a
  have same := TM.reachesIn_right_unique a c
  rw [same,right] at left
  exact Nat.add_left_cancel left.symm

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.positive_site
#print axioms CoastlineQ.Own.Cube.contact
#print axioms CoastlineQ.Own.Cube.separate
