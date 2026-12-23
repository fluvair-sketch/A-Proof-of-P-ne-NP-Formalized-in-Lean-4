import SquareFace
import SquareToffoli

/-! The same literal assignment supplies the four projected corners,
the six cubical edges, and the spare coordinate for both rules. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}

open Spot (spare)
def plant (z : W) (a : TotalAssignment) :=
  vertex (Spot.plain z) a ∧ Spot.project z a=Chambers.zero ∧ a 2=true

theorem seed (h : Spot.on z) : ∃ a, plant z a := by
  obtain ⟨a,e,k⟩ := upper h
  let b := adjust a false false
  have u := put e false false
  exact ⟨b,(original z b).mpr ⟨u,rfl,rfl⟩,(activation b u k).1,k⟩

def sheet (z : W) (a : TotalAssignment) (X Y Z B : ℝ) : Space :=
  fun i => if i=0 then Z else if i=1 then Y else if i=2 then X
    else if i=spare z then B else draw a i
variable {X Y Z B : ℝ}
@[simp] theorem atX (z : W) (a : TotalAssignment) (X Y Z B : ℝ) : sheet z a X Y Z B 2=X := rfl
@[simp] theorem atY (z : W) (a : TotalAssignment) (X Y Z B : ℝ) : sheet z a X Y Z B 1=Y := rfl
@[simp] theorem atZ (z : W) (a : TotalAssignment) (X Y Z B : ℝ) : sheet z a X Y Z B 0=Z := rfl
@[simp] theorem atB (z : W) (a : TotalAssignment) (X Y Z B : ℝ) :
    sheet z a X Y Z B (spare z)=B := by
  have := (Spot.space z).1
  simp [sheet,show spare z≠0 by omega,show spare z≠1 by omega,show spare z≠2 by omega]
theorem later (z : W) (a : TotalAssignment) (x : 2 < i) (y : i≠spare z) :
    sheet z a X Y Z B i=draw a i := by
  simp [sheet,y,show i≠0 by omega,show i≠1 by omega,x.ne']
theorem continuous_sheet {T : Type*} [TopologicalSpace T]
    (z : W) (a : TotalAssignment) {X Y Z B : T → ℝ}
    (s : Continuous X) (t : Continuous Y) (u : Continuous Z) (v : Continuous B) :
    Continuous (fun q => sheet z a (X q) (Y q) (Z q) (B q)) := by
  apply continuous_pi;intro i
  unfold sheet;split_ifs <;> first | exact s | exact t | exact u | exact v | exact continuous_const

theorem face_data (h : plant z a) (t : corner (sheet z a X Y Z B) b) : rest z b := by
  have m : ∀ i, i≠2 → i≠spare z → adjust b false false i=a i := by
    intro i v k
    have f := ((original z a).mp h.1).2
    by_cases e : i=0
    · subst i;exact f.1.symm
    by_cases l : i=1
    · subst i;exact f.2.symm
    rw [keep (by omega)]
    exact Chambers.Geo.agree t i (later _ _ (by omega) k)
  have c := (Spot.rectangle h.1 h.2.1 h.2.2 m).1
  exact change ((original _ _).mp c).1 (fun _ q => keep q _ _)

theorem seen (h : plant z a) : proj z (sheet z a X Y Z B)=0 := by
  have k : proj z (draw a)=0 := by rw [Spot.vertices,h.2.1,Spot.bottom]
  have l := Spot.spacer z
  funext i
  have p := congrFun k i
  by_cases e : i<Spot.n z
  · rw [proj,ite_eq_left e] at p ⊢
    rw [later _ _ (by omega) (by unfold spare;omega)]
    exact p
  exact ite_eq_right e

def permitted (d : Bool) (X Y Z : ℝ) :=
  (X≠1 → Y≠1 → Z=0) ∧ (X≠0 → Y≠0 → Z=if d then 1 else 0)
theorem allowed (h : p∈cube (form d z)) : permitted d (p 2) (p 1) (p 0) := by
  have r (m) := ((actual _ _ _).mp (h.2 _ (corner_of p m))).2
  constructor
  · intro x y
    have t := (r (fun i => i=0)).1 (by simp [co,x]) (by simp [co,y])
    simpa [co] using t
  intro x y
  cases d
  · have t := (r (fun _ => True)).2 (by simp [co,x]) (by simp [co,y])
    simpa [co] using t
  have t := (r (fun i => i≠0)).2 (by simp [co,x]) (by simp [co,y])
  simpa [co] using t

theorem evaluation (r : permitted d (p 2) (p 1) (p 0)) (h : corner p a) :
    rule d (a 0) (a 1) (a 2) := by
  have f (i) (e : a i=false) : p i≠1 :=
    fun k => Bool.false_ne_true (e.symm.trans ((h i).2 k))
  have t (i) (e : a i=true) : p i≠0 :=
    fun k => Bool.false_ne_true (((h i).1 k).symm.trans e)
  refine ⟨fun x y => (h 0).1 (r.1 (f 2 x) (f 1 y)),fun x y => ?_⟩
  have g := r.2 (t 2 x) (t 1 y)
  cases d
  · exact (h 0).1 g
  exact (h 0).2 g

theorem bounds (s : Flags.unit X) (t : Flags.unit Y) (v : Flags.unit Z) (b : Flags.unit B) :
    unit (sheet z a X Y Z B) := by
  intro i;unfold sheet draw
  split_ifs <;> first | exact s | exact t | exact v | exact b | exact ⟨le_rfl,zero_le_one⟩ |
    exact ⟨zero_le_one,le_rfl⟩

theorem valid (h : plant z a) (s : Flags.unit X) (t : Flags.unit Y) (v : Flags.unit Z)
    (b : Flags.unit B) (r : permitted d X Y Z) : sheet z a X Y Z B∈fiber d z 0 :=
  ⟨⟨bounds s t v b,fun _ k => (actual _ _ _).mpr ⟨face_data h k,evaluation r k⟩⟩,seen h⟩

theorem symmetric (h : plant z a) (s : Flags.unit X) (t : Flags.unit Y)
    (b : Flags.unit B) : sheet z a X Y 0 B∈fiber false z 0 :=
  valid h s t ⟨le_rfl,zero_le_one⟩ b ⟨fun _ _ => rfl,fun _ _ => rfl⟩
end
end KnotRoundTrip.Next.Square
