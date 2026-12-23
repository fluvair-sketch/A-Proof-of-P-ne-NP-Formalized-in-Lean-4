import FlagFace
import FlagHomotopy

/-! Independent closed error intervals on the actual coordinates.
Zero radii fix their coordinates exactly, including any desired
visible projection. No choice of a nearest feasible point has to
vary continuously. The ambient topology is the product topology. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

def sameFace (p q : Space) :=
  ∀ i, (p i=0 → q i=0) ∧ (p i=1 → q i=1)
def respects (r p q : Space) := sameFace p q ∧ ∀ i, r i=0 → q i=p i
def near (r p q : Space) := ∀ i, |p i-q i|≤r i
def tube (S : Set Space) (r : Space) :=
  {p | unit p ∧ ∃ q∈S, near r p q}
def view (r p : Space) : Space := fun i => if r i<1/2 then p i else 1/2
def shadow (S : Set Space) (r : Space) := view r '' S

structure Good (S : Set Space) (r : Space) : Prop where
  positive : ∀ i, 0≤r i
  bounded : ∀ p∈S, unit p
  closed : ∀ p∈S, ∀ q, unit q → respects r p q → q∈S

theorem included (v : Good S r) : S ⊆ tube S r :=
  fun p t => ⟨v.bounded _ t,_,t,fun i => by simpa using v.positive i⟩

theorem face (h : p∈cube φ) (u : unit q) (v : sameFace p q) : q∈cube φ :=
  ⟨u,fun a k => h.2 a fun i => ⟨fun b => (k i).1 ((v i).1 b),fun b => (k i).2 ((v i).2 b)⟩⟩

theorem board (φ : CNF) (h : ∀ i, 0≤r i) : Good (cube φ) r :=
  ⟨h,fun _ p => p.1,fun _ p _ u v => face p u v.1⟩

theorem face_line (u : unit p) (v : unit q) (a : respects r x p) (b : respects r x q) (t : I) :
    respects r x (line p q t) := by
  have k := (along u v t).2
  have m (i) (f : ℝ) (s : p i=f) (h : q i=f) := (k i (s.trans h.symm)).trans s
  exact ⟨fun i => ⟨fun e => m _ _ ((a.1 i).1 e) ((b.1 i).1 e),
      fun e => m _ _ ((a.1 i).2 e) ((b.1 i).2 e)⟩,
    fun i e => m _ _ (a.2 i e) (b.2 i e)⟩

theorem segment (v : Good S r) (p0 : x∈S) (u : unit p) (k : unit q)
    (a : respects r x p) (b : respects r x q) (t : I) : line p q t∈S :=
  v.closed x p0 _ (along u k t).1 (face_line u k a b t)

theorem ident (r p : Space) : respects r p p :=
  ⟨fun _ => ⟨id,id⟩,fun _ _ => rfl⟩
theorem same_line (r : Space) (t : I) (p q : Space) : view r (line p q t)=line (view r p) (view r q) t := by
  funext i
  change (if r i<1/2 then Flags.blend t (p i) (q i) else 1/2)=
    Flags.blend t (view r p i) (view r q i)
  rw [view,view]
  split
  · rfl
  exact (Flags.blend_fixed _ _).symm
theorem c_view (r : Space) : Continuous (view r) := by
  apply continuous_pi
  intro i
  unfold view
  split
  · exact continuous_apply _
  exact continuous_const

theorem measured (v : Good S r) (h : p∈S) : unit (view r p) ∧ near r (view r p) p := by
  have u := v.bounded _ h
  constructor
  · intro i;rw [view];split
    · exact u i
    norm_num
  intro i
  rw [view]
  split
  · simpa using v.positive i
  rename_i e
  rw [abs_le]
  constructor <;> linarith [(u i).1,(u i).2]

theorem subset (v : Good S r) : shadow S r ⊆ tube S r := by
  rintro _ ⟨p,h,rfl⟩
  exact ⟨(measured v h).1,p,h,(measured v h).2⟩

theorem combine (h : near r p q) (k : near r x y) (t : I) :
    near r (line p x t) (line q y t) := by
  intro i
  have f := abs_le.mp (h i)
  have g := abs_le.mp (k i)
  have a : 0≤1-(t:ℝ) := sub_nonneg.mpr t.2.2
  have b := t.2.1
  change |((1-(t:ℝ))*p i+(t:ℝ)*x i)-((1-(t:ℝ))*q i+(t:ℝ)*y i)|≤r i
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left f.1 a,mul_le_mul_of_nonneg_left g.1 b]
  linarith [mul_le_mul_of_nonneg_left f.2 a,mul_le_mul_of_nonneg_left g.2 b]

theorem motion {X : Type*} [TopologicalSpace X] {f g : C(X,↥S)}
    (h : ∀ x t, line (f x).val (g x).val t∈S) : f.Homotopic g :=
  Flags.sweep (fun x => line (f x.2).val (g x.2).val x.1)
    (Flags.line_c (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd)) continuous_fst)
    (fun x => h x.2 x.1) (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)
end
end KnotRoundTrip.Next.Offset
