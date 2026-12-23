import SensitivityMeasure

/-! A universal edge obstruction. The map may examine the
entire upper ticket and the entire packet, with arbitrary advice
and no clock. The weak form uses only two anchored values. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def solves (n : ℕ) (R : Bits → Bits) :=
  ∀ u, valid n true u → target (page n) false (R (encode (page n) u))
def fixes (n : ℕ) (R : Bits → Bits) :=
  ∀ u, valid n false u → R (encode (page n) (set (page n) true u))=encode (page n) u
def restorer (n : ℕ) (R : Bits → Bits) := solves n R ∧ fixes n R
def color (n : ℕ) (R : Bits → Bits) (u : TotalAssignment) :=
  value n (Assignment.get (R (encode (page n) u)))
def seesBoth (n : ℕ) (R : Bits → Bits) :=
  ∀ b, ∃ u, valid n true u ∧ color n R u=b
def badEdge (n : ℕ) (R : Bits → Bits) :=
  ∃ x y : Bits, x.length=size (page n) ∧ y.length=size (page n) ∧
    target (page n) true x ∧ target (page n) true y ∧
    distance n x y=1 ∧ 8*n+1≤distance n (R x) (R y)

theorem encode_eq (h : ∀ i<size (page n), u i=v i) :
    encode (page n) u=encode (page n) v := by
  apply List.ext_getElem
  · simp [encode]
  intro i l _
  have b : i<size (page n) := l.trans_eq (Assignment.ofFn_length _ _)
  simpa only [encode,Assignment.ofFn,List.getElem_map,List.getElem_range] using h i b
theorem stable (n : ℕ) (R : Bits → Bits) (h : ∀ i<size (page n), u i=v i) :
    color n R u=color n R v := by rw [color,color,encode_eq h]
theorem change (k : seesBoth n R) :
    ∃ u v, valid n true u ∧ valid n true v ∧ Chambers.near u v ∧ color n R u≠color n R v := by
  by_contra! no
  have h : edge (size (page n)) (ok (page n) {peak with mode:=true}) (color n R) :=
    ⟨fun _ _ => stable _ _,fun u v a b l => no u v a b l⟩
  have e : ({peak with mode:=true} : Slot)≠peak := by
    intro t;have q := congrArg Slot.mode t;contradiction
  obtain ⟨a,u,y⟩ := k false
  obtain ⟨b,v,t⟩ := k true
  exact Bool.false_ne_true (y.symm.trans ((connected e h u v).trans t))
theorem changes_one (h : Chambers.near u v) (t : color n R u≠color n R v) :
    hamming n u v=1 := by
  have p : ∃ i<size (page n), u i≠v i := by
    by_contra! k
    exact t (stable _ _ k)
  obtain ⟨i,s,g⟩ := p
  have q : 0<hamming n u v := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr s,g⟩⟩
  exact le_antisymm (near h) q

theorem unavoidable (e : 0<n) (c : solves n R) (u : seesBoth n R) : badEdge n R := by
  obtain ⟨a,b,p,q,h,v⟩ := change u
  exact ⟨encode (page n) a,encode (page n) b,Assignment.ofFn_length _ _,Assignment.ofFn_length _ _,
    emits p,emits q,(compare _ _ _).trans (changes_one h v),
    far e (exact (c a p)) (exact (c b q)) v⟩
theorem anchored (e : 0<n) (r : fixes n R) (h : valid n false u) :
    color n R (set (page n) true u)=value n u := by
  rw [color,r u h]
  exact Assignment.ofFn_get _ (data_size e (Nat.zero_le _))

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
