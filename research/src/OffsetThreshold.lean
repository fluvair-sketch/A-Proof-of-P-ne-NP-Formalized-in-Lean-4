import OffsetDistance

/-! A real, non-asymptotic protection criterion. The two radii
must cross 1/2 simultaneously to permit connectivity. The lower
bound quantifies over ALL continuous extensions on this fiber. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

def watched (d : Bool) (i : ℕ) := i=2 ∨ i=idx d
theorem shown (h : p∈fiber d u y) (e : watched d i) : p i=p 2 := by
  rcases e with rfl|rfl
  · rfl
  exact agrees h.1
theorem barrier (n : ¬openBoth d r) : ∃ i, watched d i ∧ r i<1/2 := by
  by_cases v : 1/2≤r 2
  · exact ⟨_,.inr rfl,lt_of_not_ge (fun t => n ⟨v,t⟩)⟩
  exact ⟨_,.inl rfl,lt_of_not_ge v⟩
theorem excludes (n : ¬openBoth d r) (e : S⊆tube (fiber d u y) r)
    (l : p∈S) (a : p∈fiber d u y) (g : p 2=0)
    (h : q∈S) (b : q∈fiber d u y) (j : q 2=1) : ¬IsPreconnected S := by
  intro t
  obtain ⟨i,f,m⟩ := barrier n
  have between : (1/2:ℝ)∈Set.Icc (p i) (q i) := by rw [shown a f,shown b f,g,j];norm_num
  obtain ⟨x,k,v⟩ := t.intermediate_value l h (continuous_apply i).continuousOn between
  change x i=1/2 at v
  obtain ⟨_,z,w,u⟩ := e k
  have c := abs_le.mp (u i)
  rw [v,shown w f] at c
  rcases Spot.discrete w.1 with l|l <;> linarith

theorem separated (n : ∀ i, 0≤r i) (b : Spot.on u) (m : ¬openBoth d r) :
    ¬IsPreconnected (tube (fiber d u 0) r) := by
  have z : (0:Space)∈cube (Elevator.Middle.expand u) :=
    Spot.bottom ▸ Chambers.Geo.include_vertex b.2
  have l := Spot.home d z
  obtain ⟨p,a,j⟩ := Spot.high_point d b
  exact excludes m Set.Subset.rfl (current _ _ _ n l) l (Spot.section_off _ _)
    (current _ _ _ n a) a j

theorem classification (d : Bool) (n : ∀ i, 0≤r i)
    (b : y∈cube (Elevator.Middle.expand u)) :
    let U := tube (fiber d u y) r
    (¬IsPreconnected U ↔ y=0 ∧ Spot.on u ∧ ¬openBoth d r) ∧
    (¬IsConnected U ↔ y=0 ∧ Spot.on u ∧ ¬openBoth d r) ∧
    (¬IsPathConnected U ↔ y=0 ∧ Spot.on u ∧ ¬openBoth d r) := by
  by_cases e : y=0 ∧ Spot.on u ∧ ¬openBoth d r
  · obtain ⟨rfl,a,c⟩ := e
    have j := separated n a c
    exact ⟨iff_of_true j ⟨rfl,a,c⟩,iff_of_true (fun h => j h.2) ⟨rfl,a,c⟩,
      iff_of_true (fun h => j h.isConnected.2) ⟨rfl,a,c⟩⟩
  have k : openBoth d r ∨ ¬(y=0 ∧ Spot.on u) := by tauto
  have j := joins b n k
  exact ⟨iff_of_false (not_not.mpr j.isConnected.2) e,iff_of_false (not_not.mpr j.isConnected) e,
    iff_of_false (not_not.mpr j) e⟩

def accurate (d : Bool) (u : W) (r : Space) (F : Space → Space) :=
  ContinuousOn F (flat u 0) ∧ Set.MapsTo F (flat u 0) (tube (fiber d u 0) r) ∧
  ∀ a, Chambers.vertex (plain u) a → Spot.project u a=Chambers.zero →
    F (draw a)=draw (toggle d a)

theorem forced (b : Spot.on u) {F : Space → Space} (h : accurate d u r F) :
    openBoth d r := by
  by_contra n
  have z : (0:Space)∈cube (Elevator.Middle.expand u) :=
    Spot.bottom ▸ Chambers.Geo.include_vertex b.2
  have pre := (Spot.trivial z).isConnected.2.image F h.1
  have incl (a) (v : Chambers.vertex (form d u) a) (p : Spot.project u a=Chambers.zero) :
      draw a∈F '' flat u 0 ∧ draw a∈fiber d u 0 := by
    refine ⟨⟨_,Spot.flat_release d v p,?_⟩,Chambers.Geo.include_vertex v,?_⟩
    · rw [h.2.2 _ ((Spot.swap_vertices _ _ _).mpr v) ((Spot.projected _ _ _).trans p),Spot.invert]
    rw [Spot.vertices,p,Spot.bottom]
  obtain ⟨a,p,j⟩ := (Spot.entire d u).mpr b
  obtain ⟨v,t⟩ := Spot.written d b.2
  have k := incl _ v t
  have g := incl _ p (Spot.lit p j).1
  exact excludes n h.2.1.image_subset k.1 k.2 (by simp [draw,Spot.clean])
    g.1 g.2 (by simp [draw,j]) pre

theorem optimal (n : ∀ i, 0≤r i) (d : Bool) (u : W) :
    ((∃ F, accurate d u r F) ↔ (Spot.on u → openBoth d r)) ∧
    ((∃ F, accurate d u r F) ↔ accurate d u r (shear d 1)) := by
  have q : (Spot.on u → openBoth d r) → accurate d u r (shear d 1) := by
    intro t
    have e : openBoth d r ∨ ¬((0:Space)=0 ∧ Spot.on u) := by tauto
    exact ⟨(fixed_c _ _).continuousOn,close_all n e,fun _ k _ => bit_action _ k⟩
  have h : (∃ F, accurate d u r F) → (Spot.on u → openBoth d r) :=
    fun ⟨_,a⟩ e => forced e a
  exact ⟨⟨h,fun t => ⟨_,q t⟩⟩,⟨fun a => q (h a),fun a => ⟨_,a⟩⟩⟩
end
end KnotRoundTrip.Next.Offset
