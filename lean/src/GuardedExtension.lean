import ExtraOracle

/-! Include the leading Boolean port bit in the low-degree extension
itself. The primary oracle has no hidden extra data in the other port.
Every length below 7 is zero, and each longer Boolean truth table is
the disjunction of eight word-equality tests. -/
namespace BarrierRoundTrip.Guarded
open Complexity OracleDiagonal
open ExtensionBound (vertex)
open HiddenPanel (Coords panel route address)
open ProjectedDensity (Witness)
open Weave.OddCube (Corner)
open MvPolynomial
open scoped Classical
noncomputable section

abbrev W := List Bool
abbrev Vars (n : ℕ) := Option (Coords n)
variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

def blank (K : ι → Type) : Wiring.Port K := fun _ => .leaf false
def base (i : ι) (A : Oracle K) := Wiring.read i (blank K) A
def block {n : ℕ} (g : Bool) (r s : Corner) (w : Witness n) : W :=
  [g,r.1,r.2.1,r.2.2,s.1,s.2.1,s.2.2] ++ List.ofFn w

theorem raw (i : ι) (A : Oracle K) {n : ℕ} (g : Bool) (r s : Corner) (w : Witness n) :
    base i A (block g r s w) = (g && panel (A n).label (A n).word r s w) := by
  cases g
  · rfl
  · exact AccessGap.read_cell i (blank K) A r s w

omit [∀ i, Field (K i)] in
theorem blocks {n : ℕ} (u : W) (len : u.length = n+7) :
    ∃ (g : Bool) (r s : Corner) (w : Witness n), u = block g r s w := by
  obtain _|⟨g,u⟩ := u
  · simp at len
  obtain _|⟨a,u⟩ := u
  · simp at len
  obtain _|⟨b,u⟩ := u
  · simp at len
  obtain _|⟨c,u⟩ := u
  · simp at len
  obtain _|⟨d,u⟩ := u
  · simp at len
  obtain _|⟨e,u⟩ := u
  · simp at len
  obtain _|⟨f,u⟩ := u
  · simp at len
  have size : u.length = n := by simp only [List.length_cons] at len;omega
  subst n
  refine ⟨g,(a,b,c),(d,e,f),u.get,?_⟩
  rw [block,List.ofFn_get]
  rfl

theorem short (i : ι) (A : Oracle K) (w : W) (small : w.length < 7) :
    base i A w = false := by
  unfold base Wiring.read Wiring.joined
  split
  · rfl
  · simp only [List.length_cons] at small;omega
  · rfl

theorem eight (i : ι) (A : Oracle K) (n : ℕ) :
    ∃ S : Finset W, S.card = 8 ∧ (∀ v ∈ S, v.length = n+7) ∧
      ∀ v : W, v.length = n+7 → (base i A v = true ↔ v ∈ S) := by
  let row := fun r => block true r (route (A n).label r) (A n).word
  have inj : Function.Injective row := by
    intro r s eq
    rcases r with ⟨r₁,r₂,r₃⟩
    rcases s with ⟨s₁,s₂,s₃⟩
    simp only [row,block,List.cons_append,List.cons.injEq] at eq
    exact Prod.ext eq.2.1 (Prod.ext eq.2.2.1 eq.2.2.2.1)
  refine ⟨Finset.univ.image row,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ];decide
  · intro v hv
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hv
    simp only [row,block,List.length_append,List.length_ofFn,List.length_cons,List.length_nil]
    omega
  · intro v len
    constructor
    · intro yes
      obtain ⟨g,r,s,w,rfl⟩ := blocks v len
      rw [raw,Bool.and_eq_true,HiddenPanel.unique] at yes
      obtain ⟨rfl,rfl,rfl⟩ := yes
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
    · intro mem
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp mem
      unfold row
      rw [raw,Bool.and_eq_true,HiddenPanel.unique]
      exact ⟨rfl,rfl,rfl⟩

def point {n : ℕ} (g : Bool) (r s : Corner) (w : Witness n) : Vars n → Bool
  | none => g
  | some u => address r s w u

omit [∀ i, Field (K i)] in
theorem all_points {n : ℕ} (x : Vars n → Bool) :
    ∃ g r s w, x = point (n:=n) g r s w := by
  obtain ⟨r,s,w,eq⟩ := HiddenPanel.all_addresses (x ∘ some)
  refine ⟨x none,r,s,w,?_⟩
  funext u
  cases u with
  | none => rfl
  | some y => exact (congrFun eq y).symm

def ext (A : Oracle K) (n : ℕ) (i : ι) : MvPolynomial (Vars n) (K i) :=
  X none * rename some ((A n).poly i)

theorem degree (A : Oracle K) (n : ℕ) (i : ι) (u : Vars n) :
    degreeOf u (ext A n i) ≤ 2 := by
  unfold ext
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_X]
  cases u with
  | none =>
    have zero : degreeOf none (rename some ((A n).poly i)) = 0 := by
      rw [degreeOf_def,degrees_rename_of_injective (Option.some_injective (Coords n))]
      apply Multiset.count_eq_zero_of_notMem
      simp
    simp [zero]
  | some v =>
    rw [degreeOf_rename_of_injective (Option.some_injective (Coords n)),ite_eq_right (by simp),Nat.zero_add]
    exact ((A n).valid i).1 v

theorem evaluate (A : Oracle K) (n : ℕ) (i : ι) (x : Vars n → K i) :
    eval x (ext A n i) = x none * eval (x ∘ some) ((A n).poly i) := by
  rw [ext,map_mul,eval_X,eval_rename]

theorem agrees (j : ι) (A : Oracle K) (n : ℕ) (i : ι)
    (g : Bool) (r s : Corner) (w : Witness n) :
    eval (vertex (point g r s w)) (ext A n i) =
      if base j A (block g r s w) then 1 else 0 := by
  rw [evaluate,raw]
  change (if g then 1 else 0) * eval (vertex (address r s w)) ((A n).poly i) = _
  rw [((A n).valid i).2]
  cases g <;> simp

end
end BarrierRoundTrip.Guarded

#print axioms BarrierRoundTrip.Guarded.eight
#print axioms BarrierRoundTrip.Guarded.degree
#print axioms BarrierRoundTrip.Guarded.agrees
