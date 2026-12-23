import OwnCubeInstall

/-! Joint result. All algorithms precede every scale. For an arbitrary
saturated strategy, select one of its actual center errors, then pin
both ring constructions to that error in every minimal obstruction.
No assertion bounds a global program by the smaller local allowance. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Weave.OddCube Weave.Cauchy
open BarrierRoundTrip
open Port PNP.Replay
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

variable (m : Machines) {n r h : ℕ} (b : Board (3*n)) (y : W)
local notation "o" => Weave.OddCube.origin

structure Meeting (m : Machines) (b : Board (3*n)) (y : W)
    (p : Dialogue Bool r h) (e : Corner ↪ Slot (3*n)) : Prop where
  test : Fold.Extraction b m.R.fn p e o
  exact : ∀ d, (∃ q : Dialogue Bool (r+d) h,
    Joint b Finset.univ m.R.fn q ∧ Port.Legal m.reader.answers b.commonCNF.encode q) ↔ 0<d
  one : Exchange b e y (b.codes (e o)).encode b.base
  explicit : ∀ T, Core b.page T → LongRing b e y m.D.fn m.R.fn m.D.M m.D.time m.J T
  compact : Implicit.ShortRing b e y m.F m.B.fn m.R.fn m.B.M m.B.time
  table : Image.Can b e
  counts : Fintype.card (Image.Accepted b e 0 0)=2^56 ∧ Fintype.card (Image.Tables b e 0 0)=2^64
  paid : ∀ d, (∃ R : Raw.Tree (Stack.Address 0 0), R.depth≤d ∧ Image.CellSolves b e R) ↔ 64≤d
  projection : ∀ q : Polynomial ℕ, Saturation.Drop.Contract q →
    Public.matrix o q b.page b.base=Fold.output b e o p.call ∧
    Public.matrix o q b.page b.base≠Fold.output b e o (defend m.R.fn b.page) ∧
    (∀ z : W, z.length≤b.page.length^3 →
      Saturation.Drop.output (Saturation.Drop.folded q b.page z)=0xd93)

structure Scale (s : Supply) (m : Machines) (n : ℕ) (x : Qualified m.A)
    (b : Board (3*n)) (y : W) : Prop where
  size : b.page.length=m.J*2^n
  data : Page m.A x b y
  cost : AtScale b (Needle.skip m.R.M b.page) s m.R.time
  read : ∃ d : Slot (3*n) → ℕ, Function.Injective d ∧ ∀ i, Contact m.R.M b y i (d i)
  rings : ∃ S F, Rings b m.D.fn m.R.fn (2^n) S F
  core : ∃ T, Core b.page T
  all : ∀ r h, 2^(3*n)=2^h*(r+1) →
    (∃ p : Dialogue Bool r h, b.solves m.reader.answers p) ∧
    ∀ p : Dialogue Bool r h, b.solves m.reader.answers p →
      b.Balanced Finset.univ p ∧ ∃ e : Corner ↪ Slot (3*n), Meeting m b y p e

set_option maxHeartbeats 1100000 in
theorem meet {x : Qualified m.A} (data : Page m.A x b y) (size : b.page.length=m.J*2^n)
    (high : 100*m.J≤n) (eq : 2^(3*n)=2^h*(r+1)) (p : Dialogue Bool r h)
    (solves : b.solves m.reader.answers p) :
    ∃ e : Corner ↪ Slot (3*n), Meeting m b y p e := by
  have pos := m.pos
  have wide : 5≤3*n := by omega
  have big : 12≤b.page.length := by
    rw [size]
    exact (show 12≤n by omega).trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ pos))
  have ok : Fits b Finset.univ p := fun i _ => solves.2 i
  obtain ⟨e,test,can⟩ := sampled data wide m.check p ok eq
  have fee : (Finset.univ : Finset (Slot (3*n))).card=2^h*(r+1) := by
    rw [Finset.card_univ,Fintype.card_fin,eq]
  refine ⟨e,⟨test,compensation b data.pivot.base data.qualified m.check _ p ok solves.1 fee,
    exchange b e data.pivot m.check (main_row b _) data.pivot.extra,
    fun _ core => long_ring e data pos high size m.fav m.check m.D.run core,
    Implicit.short_ring e m.B.run m.program m.allCases data.pivot data.qualified big m.check,
    can,Image.native_density b e can,Image.cell_test b e can,?_⟩⟩
  intro q contract
  refine ⟨(Fold.extracted b e o data.pivot contract).trans test.atOld.symm,
    Fold.no_transfer b e o m.check contract,fun z price => ?_⟩
  rw [Saturation.Drop.on_bad contract data.qualified price,Saturation.Drop.words.2]

set_option maxHeartbeats 900000 in
theorem combine (s : Supply) (high : 100*m.J≤n) :
    ∃ (x : Qualified m.A) (b : Board (3*n)) (y : W), Scale s m n x b y := by
  obtain ⟨x,b,y,size,data,room⟩ := m.pages n high
  have positive := m.pos
  refine ⟨x,b,y,⟨size,data,Port.real b s m.R.M m.check m.R.run (by omega),
    separate b m.R.M data.pivot m.check m.R.run,
    rings b data.pivot data.qualified m.chooses m.fav m.check room,
    minimal_core b data.qualified,?_⟩⟩
  intro r h eq
  exact ⟨(Port.exact_local b m.test r h).mpr eq.le,fun p z =>
    ⟨b.forced_order z eq,meet m b y data size high eq p z⟩⟩

theorem main (s : Supply) : ∃ m : Machines, ∀ n≥100*m.J,
    ∃ (x : Qualified m.A) (b : Board (3*n)) (y : W), Scale s m n x b y := by
  obtain ⟨system⟩ := install s
  exact ⟨system,fun _ high => combine system s high⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.meet
#print axioms CoastlineQ.Own.Cube.combine
#print axioms CoastlineQ.Own.Cube.main
