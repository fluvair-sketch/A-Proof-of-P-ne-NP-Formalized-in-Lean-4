import FWAngleGate
import OwnCubePressShortlist

/-! Any prescribed finite family may be hard-coded.  The table
    depends on this family, and the resulting gate is still sound on
    every input. No uniformity in the choice of table is claimed. -/
namespace FinalWeave.LocalGate
open Complexity BarrierRoundTrip
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.OriginCut.Press.Shared
open Binary (code)
open Pairs (Input)
open Angle (W)
open scoped Classical
noncomputable section

variable {g : W → W} {d : W → W → Bool}

/-- Cache the active ports of the chosen source inputs only. -/
def activeTable (g : W → W) (S : Finset W) : Finset W :=
  S.biUnion fun x =>
    ((Thread.ports x).filter (Stars.live (g x))).image (pair x)

theorem table_iff (g : W → W) (S : Finset W) (x a : W) :
    pair x a ∈ activeTable g S ↔ x ∈ S ∧ a ∈ Thread.ports x ∧ Stars.live (g x) a := by
  constructor
  · intro h
    obtain ⟨y,m,hit⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b,v,e⟩ := Finset.mem_image.mp hit
    obtain ⟨rfl,rfl⟩ := pair_inj e
    exact ⟨m,Finset.mem_filter.mp v⟩
  rintro ⟨m,v,h⟩
  exact Finset.mem_biUnion.mpr ⟨x,m,
    Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨v,h⟩,rfl⟩⟩

def patch (g : W → W) (S : Finset W) (d : W → W → Bool) (x a : W) :=
  if x ∈ S then decide (pair x a ∉ activeTable g S) else d x a

theorem patch_public (g : W → W) (S : Finset W) (quick : Thread.Public d) :
    Thread.Public (patch g S d) := by
  have inside := (listed S).comp pairFst_mem_FP
  have absent := ((listed (activeTable g S)).comp
    (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)).not
  unfold Thread.Public at quick ⊢
  apply ((inside.and absent).or (inside.not.and quick)).of_iff
  intro z
  by_cases h : pairFst z ∈ S <;> simp [patch,h]

theorem patch_sound (S : Finset W) (safe : ∀ x, Plain.sound x (g x) (d x)) :
    ∀ x, Plain.sound x (g x) (patch g S d x) := by
  intro x a ha accept
  by_cases h : x ∈ S
  · simpa [patch,h,table_iff,ha] using accept
  exact safe x a ha (by simpa [patch,h] using accept)

theorem patch_exact (built : ∀ x, Thread.Built x (g x)) (S : Finset W)
    (d : W → W → Bool) (x : W) (h : x ∈ S) :
    Plain.price x (g x) (patch g S d x) = 1 := by
  apply (Plain.cheapest (built x) _).mpr
  intro a ha hit
  simp [patch,h,table_iff,ha,hit]

theorem finite_gate (built : ∀ x, Thread.Built x (g x)) (S : Finset W) :
    ∃ d, Thread.Public d ∧ (∀ x, Plain.sound x (g x) (d x)) ∧
      ∀ x ∈ S, Plain.price x (g x) (d x) = 1 := by
  let reject : W → W → Bool := fun _ _ => true
  have quick : Thread.Public reject :=
    (FPPred.const True).of_iff (fun _ => by simp [reject])
  have safe : ∀ x, Plain.sound x (g x) (reject x) := by
    intro x a _ eq
    exact (Bool.false_ne_true eq.symm).elim
  exact ⟨_,patch_public g S quick,patch_sound S safe,patch_exact built S reject⟩

def pages (N : ℕ) : Finset W :=
  (Finset.range (N+1)).biUnion fun E =>
    Finset.univ.image (fun p : Input E × Input E => code p.1 p.2)

theorem through_scale (built : ∀ x, Thread.Built x (g x)) (N : ℕ) :
    ∃ d, Thread.Public d ∧ (∀ x, Plain.sound x (g x) (d x)) ∧
      ∀ E ≤ N, ∀ x y : Input E,
        Plain.price (code x y) (g (code x y)) (d (code x y)) = 1 := by
  obtain ⟨r,q,s,ok⟩ := finite_gate built (pages N)
  refine ⟨r,q,s,fun E h x y => ok _ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨E,Finset.mem_range.mpr (Nat.lt_succ_of_le h),
    Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩⟩

/-- Even removing a different finite set after seeing a gate leaves
    the original separation criterion unchanged. -/
theorem outside_finite (fp : g ∈ FP) (built : ∀ x, Thread.Built x (g x)) :
    (∀ d, Thread.Public d → (∀ x, Plain.sound x (g x) (d x)) →
      ∀ S : Finset W, ∃ x ∉ S, 3 ≤ Plain.price x (g x) (d x)) ↔
      Complexity.P ≠ Complexity.NP := by
  rw [← Plain.separate fp built]
  constructor
  · intro h r q s
    obtain ⟨x,_,bad⟩ := h r q s ∅
    exact ⟨x,bad⟩
  intro h r q s S
  obtain ⟨x,bad⟩ := h _ (patch_public g S q) (patch_sound S s)
  have outside : x ∉ S := by
    intro m
    rw [patch_exact built S r x m] at bad
    omega
  have same : patch g S r x = r x := by
    funext a
    rw [patch,ite_eq_right outside]
  rw [same] at bad
  exact ⟨x,outside,bad⟩

end
end FinalWeave.LocalGate

#print axioms FinalWeave.LocalGate.finite_gate
#print axioms FinalWeave.LocalGate.through_scale
#print axioms FinalWeave.LocalGate.outside_finite
