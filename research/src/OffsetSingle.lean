import OffsetLift

/-! Explicit inverse to the projection erasing a single bit.
Every homotopy in the original slice remains a genuine solution.
A compressed projection retains only images of old faces. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

variable {P : Pins}
def dropBit (φ : CNF) (P : Pins) (j : ℕ) : C(↥(slice φ P),↥(image φ P j)) :=
  ⟨fun p => ⟨erase j p.val,_,p.2,rfl⟩,((c_erase j).comp continuous_subtype_val).subtype_mk _⟩
def raiseBit (φ : CNF) (P : Pins) (j : ℕ) (e : ¬P.pinned j) (b : j<Chambers.width φ) :
    C(↥(image φ P j),↥(slice φ P)) :=
  ⟨fun p => ⟨lift φ P j p.val,by
    obtain ⟨p,u⟩ := p
    obtain ⟨x,h,rfl⟩ := u
    exact legal_lift h e b⟩,((c_lift φ P j).comp continuous_subtype_val).subtype_mk _⟩
def reduce (φ : CNF) (P : Pins) : C(↥(slice φ P),↥(slice φ P)) :=
  ⟨fun p => ⟨_,to_vertex p.property⟩,((c_round P).comp continuous_subtype_val).subtype_mk _⟩

theorem off_axis (φ : CNF) (P : Pins) (p : Space) (n : i≠j) :
    lift φ P j (erase j p) i=round P p i := by
  simp only [lift,there n,round,erase,snap]

theorem return_path (u : p∈slice φ P) (e : ¬P.pinned j) (b : j<Chambers.width φ) (t : I) :
    line (round P p) (lift φ P j (erase j p)) t∈slice φ P := by
  have a := to_vertex u
  have c := legal_lift u e b
  obtain ⟨v,h⟩ := along a.1.1 c.1.1 t
  exact ⟨Spot.convex_edge a.1 c.1 (j:=j) (fun _ d => (off_axis _ _ _ d).symm) h v,
    fun i k => (h i ((a.2 i k).trans (c.2 i k).symm)).trans (a.2 i k)⟩

theorem erase_line (p q : Space) (j : ℕ) (t : I) :
    erase j (line p q t)=line (erase j p) (erase j q) t := by
  funext i
  change erase j (line p q t) i=Flags.blend t (erase j p i) (erase j q i)
  by_cases h : i=j
  · subst i;simp only [erase,here,Flags.blend_fixed]
  simp only [erase,there h];rfl

theorem projected_path (u : p∈image φ P j) (t : I) :
    line p (erase j (lift φ P j p)) t∈image φ P j := by
  obtain ⟨x,k,rfl⟩ := u
  have e : erase j (lift φ P j (erase j x))=erase j (round P x) := by
    funext i
    by_cases q : i=j
    · subst i;rw [erase,here,erase,here]
    simpa only [erase,there q] using off_axis φ P x q
  exact ⟨_,within k t,by rw [erase_line,e]⟩

def one_axis (φ : CNF) (P : Pins) (j : ℕ) (e : ¬P.pinned j) (b : j<Chambers.width φ) :
    ↥(slice φ P) ≃ₕ ↥(image φ P j) where
  toFun := dropBit φ P j
  invFun := raiseBit φ P j e b
  left_inv := by
    have f : (ContinuousMap.id _).Homotopic (reduce φ P) :=
      motion fun p t => within p.2 t
    have g : (reduce φ P).Homotopic ((raiseBit φ P j e b).comp (dropBit φ P j)) :=
      motion fun p t => return_path p.2 e b t
    exact (f.trans g).symm
  right_inv := (motion (f:=ContinuousMap.id _)
    (g:=(dropBit φ P j).comp (raiseBit φ P j e b)) (fun p t => projected_path p.2 t)).symm

theorem only_one (h : 1/2≤r j) (u : ∀ i, i≠j → r i<1/2) : view r=erase j := by
  funext p i
  by_cases e : i=j
  · subst i;rw [view,ite_eq_right (not_lt_of_ge h),erase,here]
  rw [view,ite_eq_left (u _ e),erase,there e]

theorem tolerance (f : ∀ i, 0≤r i) (v : fixes P r) (h : 1/2≤r j)
    (u : ∀ i, i≠j → r i<1/2) (b : j<Chambers.width φ) :
    Nonempty (↥(tube (slice φ P) r) ≃ₕ ↥(slice φ P)) := by
  have e : ¬P.pinned j := by intro p;rw [v _ p] at h;norm_num at h
  have eq : shadow (slice φ P) r=image φ P j := by rw [shadow,only_one h u];rfl
  have t : Nonempty (↥(tube (slice φ P) r) ≃ₕ ↥(shadow (slice φ P) r)) :=
    ⟨equivalence (good f v _)⟩
  rw [eq] at t
  exact ⟨t.some.trans (one_axis φ P j e b).symm⟩
end
end KnotRoundTrip.Next.Offset
