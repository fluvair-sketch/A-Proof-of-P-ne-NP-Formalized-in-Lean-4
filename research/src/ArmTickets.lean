import ArmOrder

/-! A report can include an arbitrary history. The centre sees that
report and the queried address. If only one complete middle board is
allowed and there are no distinguishing observations, take a constant
report. The full resulting board is not an input to this gate. -/
namespace KnotRoundTrip.Next.Arms
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built marks)
open Register (Gate)
open Fan (Block)
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {C : Type} {f : Block n → C} {D : C → W → Bool} {g : W → W}

def safe (g : W → W) (f : Block n → C) (D : C → W → Bool) :=
  ∀ v, Plain.sound (panel v) (g (panel v)) (D (f v))
def gate (f : Block n → C) (D : C → W → Bool) (v : Block n) : Gate := fun _ => D (f v)
def raw (g : W → W) (f : Block n → C) (D : C → W → Bool) (v : Block n) :=
  Plain.price (panel v) (g (panel v)) (D (f v))
def cost (g : W → W) (f : Block n → C) (D : C → W → Bool) (v : Block n) :=
  Plain.price (panel v) (g (panel v)) (Reverse.norm (gate f D v) (panel v))

def pool (f : Block n → C) (v : Block n) := univ.filter fun u => f u=f v
def accepted (f : Block n → C) (v : Block n) := (pool f v).filter fun u => below u v
def optimum (f : Block n → C) (c : C) (a : W) :=
  decide (∃ u, f u=c ∧ Fan.code u=a)

theorem sound_iff (b : ∀ x, Built x (g x)) :
    safe g f D ↔ ∀ u, D (f u) (Fan.code u)=true := by
  constructor
  · intro s u
    exact Plain.says_no (b _) ((Thread.missing (b _) _).mpr (primary u)) _ (s _)
  intro f v a q e
  apply ((b _).2.2 _ (((b _).2.1 _).mpr (Thread.allowed.mp q))).mpr
  intro win
  have h := (Thread.max_unique _).unique win (primary v)
  rw [h,f] at e;contradiction

theorem honest (b : ∀ x, Built x (g x)) (f : Block n → C) : safe g f (optimum f) :=
  (sound_iff b).mpr fun u => decide_eq_true ⟨u,rfl,rfl⟩

theorem held (b : ∀ x, Built x (g x)) (s : safe g f D) (v : Block n) :
    (pool f v).image Fan.code ⊆ marks (panel v) (D (f v)) ∧
    (accepted f v).image Fan.code ⊆ Reverse.firstSet (gate f D v) (panel v) := by
  have transfer {u : Block n} (m : u∈pool f v) : D (f v) (Fan.code u)=true := by
    rw [←(mem_filter.mp m).2];exact (sound_iff b).mp s _
  constructor
  · intro a m
    obtain ⟨u,e,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨port u v,transfer e⟩
  intro a m
  obtain ⟨u,e,rfl⟩ := mem_image.mp m
  obtain ⟨p,le⟩ := mem_filter.mp e
  exact Reverse.first_mem.mpr ⟨transfer p,(ordered u v).mpr le⟩

theorem exact_sets (b : ∀ x, Built x (g x)) (f : Block n → C) (v : Block n) :
    marks (panel v) (optimum f (f v))=(pool f v).image Fan.code ∧
    Reverse.firstSet (gate f (optimum f) v) (panel v)=(accepted f v).image Fan.code := by
  obtain ⟨l,r⟩ := held b (honest b f) v
  refine ⟨Finset.Subset.antisymm ?_ l,Finset.Subset.antisymm ?_ r⟩
  · intro a m
    obtain ⟨u,e,rfl⟩ := of_decide_eq_true (mem_filter.mp m).2
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  intro a m
  obtain ⟨h,c⟩ := Reverse.first_mem.mp m
  obtain ⟨u,e,rfl⟩ := of_decide_eq_true h
  exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,
    (ordered _ _).mp c⟩,rfl⟩

theorem prices (b : ∀ x, Built x (g x)) (s : safe g f D) (v : Block n) :
    raw g f D v+1=2*(marks (panel v) (D (f v))).card ∧
    cost g f D v+1=2*(Reverse.firstSet (gate f D v) (panel v)).card := by
  have a := Reverse.original (D:=gate f D v) (b _) (s v)
  exact ⟨(Cube.marked_count (b _) (s v)).symm,by unfold cost;omega⟩

theorem formula (b : ∀ x, Built x (g x)) (f : Block n → C) (v : Block n) :
    raw g f (optimum f) v+1=2*(pool f v).card ∧
    cost g f (optimum f) v+1=2*(accepted f v).card := by
  have h := prices b (honest b f) v
  rw [(exact_sets b f v).1,(exact_sets b f v).2,card_image_of_injective _ Fan.code_inj,
    card_image_of_injective _ Fan.code_inj] at h
  exact h

theorem minimum (b : ∀ x, Built x (g x)) (s : safe g f D) (v : Block n) :
    2*(pool f v).card ≤ raw g f D v+1 ∧ 2*(accepted f v).card ≤ cost g f D v+1 := by
  obtain ⟨l,r⟩ := held b s v
  have e := card_le_card l
  have t := card_le_card r
  rw [card_image_of_injective _ Fan.code_inj] at e t
  rw [(prices b s v).1,(prices b s v).2]
  exact ⟨Nat.mul_le_mul_left _ e,Nat.mul_le_mul_left _ t⟩
end
end KnotRoundTrip.Next.Arms
