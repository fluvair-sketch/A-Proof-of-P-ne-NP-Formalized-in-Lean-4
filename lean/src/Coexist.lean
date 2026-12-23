import CommonPort
import SparseJoin

/-! In one witness, all lengths are simple nonuniformly, while no
uniform ordinary PH description can replace oracle access. A family of
extension decoders can be prescribed beforehand. The same raw oracle wins
against all of them. -/
namespace BarrierRoundTrip.Guarded
open Complexity OracleDiagonal
open ProjectedDensity (Witness)
open HiddenPanel (route)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]

theorem both_labels {A : Oracle K} (outside : Relative.target A ∉ PH)
    (b : Bool) (N : ℕ) : ∃ n ≥ N, (A n).label = b := by
  by_contra! eventual
  have simple : Relative.target A ∈ P := by
    have key := FPPred.of_bounded_key
      (take_mem_FP id_mem_FP (UnaryFn.const N)) (L:=N)
      (fun _ => List.length_take_le _ _) (fun v => v ∈ Relative.target A)
    apply FPPred.mem_P
    apply key.of_iff
    intro w
    change ((A (w.take N).length).label = true ↔ (A w.length).label = true)
    rw [List.length_take]
    rcases le_total w.length N with lo | hi
    · rw [min_eq_right lo]
    · rw [min_eq_left hi]
      have s := eventual N le_rfl
      have t := eventual w.length hi
      cases b <;> simp_all
  exact outside (P_subset_PH simple)

theorem simple_target (A : Oracle K) (n : ℕ) :
    ∃ c : Bool, ∀ w : W, w.length=n → (w ∈ Relative.target A ↔ c=true) :=
  ⟨(A n).label,fun w e => by change (A w.length).label = true ↔ _;rw [e]⟩

def truth (i : ι) (A : Oracle K) (m n : ℕ) : Stack.Address m n → Bool :=
  fun u => AccessGap.stackAt (base i A) m n u.1 u.2.2.1 u.2.1 u.2.2.2

theorem sparse (i : ι) (A : Oracle K) (m n : ℕ) : Stack.few (truth i A m n) := by
  let z := (A (m+n)).word
  let b := (A (m+n)).label
  let a : Witness m := fun j => z (Fin.castAdd n j)
  let w : Witness n := fun j => z (Fin.natAdd m j)
  have pairs (x : Witness m) (y : Witness n) :
      Fin.append x y = z ↔ x=a ∧ y=w := by
    constructor
    · intro eq
      exact ⟨funext fun j => by simpa [a] using congrFun eq (Fin.castAdd n j),
        funext fun j => by simpa [w] using congrFun eq (Fin.natAdd m j)⟩
    · rintro ⟨rfl,rfl⟩
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp [a]
      · simp [w]
  let address := fun r : Corner => (a,route b r,r,w)
  apply Stack.few_iff.mpr
  refine ⟨Finset.univ.image address,Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ];decide
  · rintro ⟨x,s,r,y⟩
    unfold truth base
    rw [AccessGap.panel]
    change HiddenPanel.panel b z r s (Fin.append x y) = true ↔ _
    rw [HiddenPanel.unique,pairs]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
    · intro mem
      obtain ⟨t,_,e⟩ := Finset.mem_image.mp mem
      simp only [address,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact ⟨rfl,rfl,rfl⟩

/-- Union of at most eight minterms even after splitting the length
between two quantifiers. The very same matrices define the hard language. -/
theorem description (i : ι) (A : Oracle K) (m n : ℕ) :
    ∃ S : Finset (Stack.Axes m n → Bool), S.card ≤ 8 ∧
      (∀ u, truth i A m n u = true ↔ ∃ y ∈ S, ∀ j, Stack.addr u j = y j) ∧
      S.card * Fintype.card (Stack.Axes m n) ≤ 8 * (m+n+6) := by
  let t := truth i A m n ∘ Stack.coordinates
  have eq : t ∘ Stack.addr = truth i A m n := rfl
  obtain ⟨S,le,read,cost⟩ := Stack.linear_dnf t (eq.symm ▸ sparse i A m n)
  exact ⟨S,le,fun u => read (Stack.addr u),cost⟩

def Joint (i : ι) (U : BooleanOracle) (enc : ℕ → Format K) (A : Oracle K) : Prop :=
  let B := base i A
  let L := Relative.target A
  AccessGap.represents B L ∧ Relative.both B L ∧ fails i U enc A ∧
    (∀ b N, ∃ n ≥ N, (A n).label = b) ∧
    (∀ n, ∃ c : Bool, ∀ w : W, w.length=n → (w ∈ L ↔ c=true)) ∧
    (∀ m n, Stack.few (truth i A m n)) ∧
    (∀ n j t, MvPolynomial.degreeOf t (ext A n j) ≤ 2) ∧
    (∀ n j g r s (w : Witness n),
      MvPolynomial.eval (ExtensionBound.vertex (point g r s w)) (ext A n j) =
        if B (block g r s w) then 1 else 0)

theorem joint [∀ i, Fintype (K i)] (i : ι) (U : BooleanOracle) (enc : ℕ → Format K) :
    ∃ A : Oracle K, Joint i U enc A := by
  obtain ⟨A,no⟩ := simultaneous i U enc
  exact ⟨A,AccessGap.exact i (blank K) A,Relative.witnesses i (blank K) A,no,
    both_labels no.2.1,simple_target A,sparse i A,degree A,agrees i A⟩
end
end BarrierRoundTrip.Guarded

#print axioms BarrierRoundTrip.Guarded.both_labels
#print axioms BarrierRoundTrip.Guarded.description
#print axioms BarrierRoundTrip.Guarded.joint
