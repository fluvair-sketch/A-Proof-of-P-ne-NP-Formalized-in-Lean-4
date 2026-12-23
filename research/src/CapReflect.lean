import CapDecision

/-! Reflect the complete warm complex across Z=1/2. This maps it
homeomorphically onto the filled control, preserves the observation,
and transports collision-free homotopies. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Square (Pair)
open Fold (target localAt)
open Spot.Ordered.Screen (slide)

def invert (z : W) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i=N z then !a i else a i
def reflect (z : W) (p : Space) : Space :=
  fun i => if i=N z then 1-p i else p i
def both (z : W) (v : Pair) : Pair := (reflect z v.1,reflect z v.2)
def pairAt (z : W) (v : Pair) :=
  v.1∈fiber true z (target z) ∧ v.2∈fiber true z (target z) ∧ v.1≠v.2

theorem involution (z : W) : Function.Involutive (reflect z) := by
  intro p;funext i;unfold reflect;split <;> simp
theorem c_reflect (z : W) : Continuous (reflect z) := by
  refine continuous_pi fun i => ?_
  unfold reflect;split
  · exact continuous_const.sub (continuous_apply _)
  exact continuous_apply _
theorem c_both (z : W) : Continuous (both z) :=
  ((c_reflect _).comp continuous_fst).prodMk ((c_reflect _).comp continuous_snd)
theorem still (z : W) (p : Space) : display z (reflect z p)=display z p := by
  funext i
  rw [display,display,reflect,reflect];split_ifs <;> first | rfl | omega

theorem turn (h : accepts d z a) : accepts (!d) z (invert z a) := by
  obtain ⟨t,v,k⟩ := h
  have e (j : ℕ) (l : 1 ≤ j) :
      inside z (invert z a) j=inside z a j := ite_eq_right (by omega : j+N z≠N z)
  have p (i) (u : i<N z) : invert z a i=a i := ite_eq_right u.ne
  have r : inside z (invert z a) 0=(!inside z a 0) := by simp [Fold.first,invert]
  refine ⟨transfer t p,?_,?_⟩
  · rw [valid,r,e 1 le_rfl,e 2 (by decide),e 3 (by decide),e 4 (by decide)]
    exact ⟨fun q => congrArg Bool.not (v.1 q),v.2.1,v.2.2.1,
      Expand.control z (fun s => (e 3 (by decide)).trans s) (fun s => (e 2 (by decide)).trans s)
        (fun _ l => (e _ (by omega)).symm) v.2.2.2⟩
  intro x y i l
  exact (p _ l).trans (k ((e 2 (by decide)).symm.trans x) ((e 3 (by decide)).symm.trans y) i l)

theorem geometric (h : p∈cube (form d z)) : reflect z p∈cube (form (!d) z) := by
  constructor
  · intro i;rw [reflect];split
    · exact ⟨sub_nonneg.mpr (h.1 _).2,sub_le_self _ (h.1 _).1⟩
    exact h.1 i
  intro a c
  have b : corner p (invert z a) := by
    intro i
    by_cases t : i=N z
    · rw [invert,ite_eq_left t]
      exact ⟨fun l => by rw [(c i).2 (by rw [reflect,ite_eq_left t,l];norm_num)];rfl,
        fun l => by rw [(c i).1 (by rw [reflect,ite_eq_left t,l];norm_num)];rfl⟩
    have q := c i
    simp only [invert,reflect,ite_eq_right t] at q ⊢;exact q
  have k := h.2 _ b
  have r := turn ((meaning _ _ _).mp k.2)
  have t : invert z (invert z a)=a := by funext i;unfold invert;split <;> simp
  rw [t] at r
  refine ⟨fun i l => ?_,(meaning _ _ _).mpr r⟩
  rw [bound] at l
  have u := k.1 i (by rw [bound];exact l)
  rwa [invert,ite_eq_right (by have := Fold.room z;omega : i≠N z)] at u

theorem carries {v : Pair} (h : Fold.pairAt false z v) : pairAt z (both z v) := by
  have t {p : Space} (k : p∈Fold.chamber false z) : reflect z p∈fiber true z (target z) :=
    ⟨geometric (d:=false) k.1,(still z p).trans k.2⟩
  exact ⟨t h.1,t h.2.1,fun r => h.2.2 ((involution z).injective r)⟩

theorem transport {P Q : I → Pair} (h : slide (Fold.pairAt false z) P Q) :
    slide (pairAt z) (both z ∘ P) (both z ∘ Q) := by
  obtain ⟨H,c,l,r,u,t,f⟩ := h
  exact ⟨both z ∘ H,(c_both z).comp c,fun i => congrArg _ (l i),fun i => congrArg _ (r i),
    fun i => congrArg _ (u i),fun i => congrArg _ (t i),fun p => carries (f p)⟩
end
end KnotRoundTrip.Next.Overall.Cap
