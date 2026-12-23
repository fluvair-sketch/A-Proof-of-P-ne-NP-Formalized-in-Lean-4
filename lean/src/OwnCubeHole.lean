import OwnCubeChoices
import OwnCubeCompact

/-! A fixed certificate cannot serve all even inputs of any
three-dimensional coordinate subcube. At a mixed odd vertex, its
neighbors bracket it numerically and cover every ordered pair. -/
namespace CoastlineQ.Own.Cube.Hull
open Complexity Complexity.TM
open KnotRoundTrip.Next
open Band (Bits)
open Implicit (Edit edited)
open scoped Classical
noncomputable section

variable {k n : ℕ} {A : TM k} {D : Finset ℕ} {w z c : Bits} {i j : ℕ}

def digit (w : Bits) (i : ℕ) := w[i]?.getD false

theorem edit_value (hi : i<w.length) :
    digit (Edit w i) i= !(digit w i) := by
  simp [Edit,digit,hi]

theorem edit_same (hi : i<w.length) (ne : j≠i) :
    (Edit w i)[j]?=w[j]? :=
  Classical.byContradiction fun h => ne ((edited hi).2.2 j h)

theorem effect (hi : i<w.length) :
    Twins.parity (Edit w i)= !(Twins.parity w) ∧
    (digit w i=true → Nat.fromBitsLE (Edit w i)<Nat.fromBitsLE w) ∧
    (digit w i=false → Nat.fromBitsLE w<Nat.fromBitsLE (Edit w i)) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero =>
      have e : Edit (b::w) 0=(!b)::w := rfl
      rw [e,Twins.parity,Twins.parity,Nat.fromBitsLE_cons,Nat.fromBitsLE_cons]
      change _ ∧ (b=true → _) ∧ (b=false → _)
      cases b <;> cases Twins.parity w <;> simp [Twins.mix]
    | succ j =>
      obtain ⟨flip,l,r⟩ := ih (show j<w.length by simpa using hi)
      have e : Edit (b::w) (j+1)=b::Edit w j := rfl
      have d : digit (b::w) (j+1)=digit w j := rfl
      rw [e,d,Twins.parity,Twins.parity,flip,Nat.fromBitsLE_cons,Nat.fromBitsLE_cons]
      refine ⟨?_,fun h => ?_,fun h => ?_⟩
      · cases b <;> cases Twins.parity w <;> rfl
      · have := l h;omega
      have := r h;omega

def outside (D : Finset ℕ) (w z : Bits) :=
  z.length=w.length ∧ ∀ i, i∉D → z[i]?=w[i]?

theorem outside.step (h : outside D w z) (u : i∈D) (hi : i<z.length) :
    outside D w (Edit z i) :=
  ⟨(edited hi).1.trans h.1,fun j m => (edit_same (j:=j) hi (fun e => m (e.symm ▸ u))).trans (h.2 j m)⟩

theorem same_bit (w : Bits) (many : 3≤D.card) :
    ∃ i∈D, ∃ j∈D, i≠j ∧ digit w i=digit w j := by
  by_contra! distinct
  have inj : Set.InjOn (digit w) ↑D :=
    fun i hi j hj h => Classical.byContradiction fun ne => distinct i hi j hj ne h
  have low : (D.image (digit w)).card≤2 := by
    simpa using (Finset.card_le_univ (D.image (digit w)))
  rw [Finset.card_image_of_injOn inj] at low
  omega

theorem odd_inside (even : Twins.parity w=false) (many : 3≤D.card) (fit : ∀ i∈D, i<w.length) :
    ∃ z, outside D w z ∧ Twins.parity z=true ∧
      (∃ i∈D, digit z i=true) ∧ ∃ j∈D, digit z j=false := by
  obtain ⟨i,a,j,b,ne,same⟩ := same_bit w many
  have h := fit i a
  have e := (effect h).1
  rw [even] at e
  have first := (edit_value h).trans (congrArg Bool.not same)
  have other : digit (Edit w i) j=digit w j := by
    rw [digit,digit,edit_same h (Ne.symm ne)]
  refine ⟨Edit w i,outside.step (w:=w) ⟨rfl,fun _ _ => rfl⟩ a h,e,?_⟩
  cases bit : digit w j with
  | false => exact ⟨⟨i,a,first.trans (by rw [bit];rfl)⟩,j,b,other.trans bit⟩
  | true => exact ⟨⟨j,b,other.trans bit⟩,i,a,first.trans (by rw [bit];rfl)⟩

theorem avoid (many : 3≤D.card) (i j : ℕ) : ∃ a∈D, i≠a ∧ j≠a := by
  have no : ¬D⊆({i,j} : Finset ℕ) := fun h =>
    (show 2<D.card from many).not_ge ((Finset.card_le_card h).trans Finset.card_le_two)
  obtain ⟨a,u,h⟩ := Finset.not_subset.mp no
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  exact ⟨a,u,Ne.symm h.1,Ne.symm h.2⟩

theorem hole (test : TestAt A w.length) (even : Twins.parity w=false)
    (many : 3≤D.card) (fit : ∀ i∈D, i<w.length) (c : Bits) :
    ∃ v, outside D w v ∧ Twins.parity v=false ∧ ¬holds A c v := by
  obtain ⟨z,locality,odd,⟨i,lo,l⟩,j,hi,h⟩ := odd_inside even many fit
  obtain ⟨⟨_,page⟩,answer⟩ := test z locality.1
  by_contra! uniform
  have supply (a : ℕ) (m : a∈D) : holds A c (Edit z a) := by
    have sz := (fit a m).trans_eq locality.1.symm
    exact uniform _ (locality.step m sz) (by rw [(effect sz).1,odd];rfl)
  have left := (fit _ lo).trans_eq locality.1.symm
  have right := (fit _ hi).trans_eq locality.1.symm
  have pattern : Pattern (holds A c) z := by
    refine ⟨⟨_,(edited left).1,supply i lo,((effect left).2.1 l).le⟩,
      ⟨_,(edited right).1,supply j hi,((effect right).2.2 h).le⟩,fun a b => ?_⟩
    obtain ⟨r,u,v,q⟩ := avoid many a b
    have s := (fit _ u).trans_eq locality.1.symm
    exact ⟨_,(edited s).1,supply r u,(edit_same s v).symm,(edit_same s q).symm⟩
  exact Bool.false_ne_true ((answer.mp (yes A (close A page pattern))).symm.trans odd)

end
end CoastlineQ.Own.Cube.Hull
#print axioms CoastlineQ.Own.Cube.Hull.effect
#print axioms CoastlineQ.Own.Cube.Hull.hole
