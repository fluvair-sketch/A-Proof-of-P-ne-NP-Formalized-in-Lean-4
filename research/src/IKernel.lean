import IContrast
import LapPartition

/-! Every scale of the original arithmetic tensor is realized by
reading a single efficient gate on actual equal-length data panels.
No global correct SAT reader or Supply is assumed here. -/
namespace KnotRoundTrip.Next.Floor.MatrixTest
open Complexity Complexity.SAT BarrierRoundTrip
open PNP PNP.Replay
open Inside (Data)
open Guard (start)
open JointLink (linked Y)
open Weave.Anchored (Rows Accepts)
open scoped Classical
noncomputable section
attribute [local irreducible] Floor.print
variable {k n : ℕ} {g : W → W}

theorem answer (u v : Data k) : rule (data u v) (start (data u v))=true ↔ u=v := by
  obtain ⟨g,_,b⟩ := Thread.build
  constructor
  · intro r
    by_contra ne
    exact (quiet b u v).2.2.2 ((priced b (fun x => safe (b x)) (Inside.blank u v)).mpr
      ⟨(conflict u v).mpr ne,r⟩)
  rintro rfl
  exact required b (fun x => safe (b x)) (Inside.blank u u)
    (mt (conflict u u).mp (fun ne => ne rfl))

def index (h : 3*n≤k^3) (i : Slot (3*n)) : Data k :=
  (Fintype.equivFinOfCardEq (Inside.population k)).symm
    (Fin.castLE (Nat.pow_le_pow_right (by decide : 0<2) h) i)

theorem distinct (h : 3*n≤k^3) : Function.Injective (index h) := by
  intro i j e
  unfold index at e
  have z := (Fintype.equivFinOfCardEq (Inside.population k)).symm.injective e
  exact Fin.ext (congrArg (fun f : Fin (2^(k^3)) => f.val) z)

def panelAt (h : 3*n≤k^3) (i j : Slot (3*n)) := data (index h i) (index h j)
def entry (h : 3*n≤k^3) (i j : Slot (3*n)) :=
  rule (panelAt h i j) (start (panelAt h i j))
def paid (h : 3*n≤k^3) : Square (3*n) :=
  Matrix.of fun i j => if entry h i j then 1 else 0

theorem value (h : 3*n≤k^3) (i j : Slot (3*n)) : entry h i j=true ↔ i=j :=
  (answer _ _).trans (distinct h).eq_iff

theorem unit (h : 3*n≤k^3) : paid h=1 := by
  ext i j
  simp only [paid,Matrix.of_apply,Matrix.one_apply,value h]

theorem original (h : 3*n≤k^3) {a : Rows} (ok : Accepts a) :
    paid h=KernelTensor.matrix a n := (unit h).trans (KernelTensor.matrix_eq ok n).symm

theorem actual_source (h : 3*n≤k^3) :
    ∃ a : Rows, a Weave.Anchored.base=Weave.OddCube.delta ∧
      Accepts a ∧ paid h=KernelTensor.matrix a n := by
  obtain ⟨a,e,l,_⟩ := (Weave.Anchored.anchored_spectrum
    (f:=Weave.OddCube.delta) rfl (true,false,false) Weave.SharedFaces.zero).mpr
    (by unfold Weave.SharedFaces.zero;decide)
  exact ⟨a,e,l,original h l⟩

theorem measured (h : 3*n≤k^3) (b : ∀ y, Thread.Built y (g y)) (i j : Slot (3*n)) :
    let x := panelAt h i j
    Plain.price x (g x) (rule x)=1 ∧ Register.exactSecond x (g x) (rule x) ∧
    (∀ F, linked F x (g x) (rule x)=0) ∧
    (Switch.collision (Floor.pair (Inside.source (index h i) (index h j))) ↔ i≠j) ∧
    16*paid h i j+(linked Y x (g x) (extra x):ℝ)=16 := by
  let u := index h i
  let v := index h j
  have e := quiet b u v
  refine ⟨cost_one _ _ (b _),e.1,e.2.1,(conflict u v).trans
    (not_congr (distinct h).eq_iff),?_⟩
  rw [unit,Matrix.one_apply]
  by_cases eq : i=j
  · subst j
    change 16*(if i=i then 1 else 0)+(linked Y (data u u) (g (data u u)) (extra (data u u)):ℝ)=16
    rw [same b u,(quiet b u u).2.1 Y];norm_num
  have big : linked Y (panelAt h i j) (g (panelAt h i j)) (extra (panelAt h i j))=16 :=
    (loud b ((distinct h).ne eq)).2.1
  rw [big,ite_eq_right eq];norm_num

def line (h : 3*n≤k^3) (i : Slot (3*n)) :=
  Finset.univ.filter (fun j => entry h i j=true)

theorem selected (h : 3*n≤k^3) (i : Slot (3*n)) : line h i={i} := by
  ext j
  rw [line,Finset.mem_filter,and_iff_right (Finset.mem_univ _),value,Finset.mem_singleton]
  exact eq_comm

theorem lanes (h : 3*n≤k^3) (i : Slot (3*n)) (q : ℕ) :
    let u := LapPrice.partitionBook (line h i)
    Accurate u q ∧ u.run.F=0 ∧ u.run.Zhat=LapPrice.diagonalOn {i} ∧
    u.run.Z=paid h ∧ u.first.price q=q*(2^(3*n)-1) ∧
    u.second.price q=q ∧ u.total q=q*2^(3*n) := by
  rw [selected]
  obtain ⟨l,r,t⟩ := LapPrice.bills ({i}:Finset (Slot (3*n))) q
  simp only [Finset.card_singleton,mul_one] at l r
  have a := LapPrice.entries ({i}:Finset (Slot (3*n)))
  have z : (LapPrice.costed {i}).Z=paid h := by
    change 1+(LapPrice.costed {i}).F=paid h
    rw [a.1,add_zero,unit]
  exact ⟨LapPrice.partition_ok _ _,a.1,a.2,z,l,r,t⟩

theorem amount (i : Slot 12) :
    let h : 3*4≤3^3 := by decide
    let u := LapPrice.partitionBook (line h i)
    Accurate u 48 ∧ u.run.Z=paid h ∧ u.first.price 48=196560 ∧
    u.second.price 48=48 ∧ u.total 48=196608 ∧
    ∀ v : Book 12, Accurate v 48 → u.total 48≤v.total 48 := by
  obtain ⟨ok,_,_,z,a,b,c⟩ := lanes (k:=3) (n:=4) (by decide) i 48
  exact ⟨ok,z,a,b,c,fun v valid => c.le.trans (total_lower v (by decide) (by decide) valid)⟩

end
end KnotRoundTrip.Next.Floor.MatrixTest
