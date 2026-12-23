import OwnScale

/-! All long fillings of a fixed prefix with a final one bit
occur as real packet *strings*. Qualification is a separate issue
and will follow from the local time and correctness hypotheses. -/
namespace CoastlineQ.Own.Cylinder
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits words words_iff)
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j)

def desc := encodeDesc (machine A)
def code (y : Bits) := pair (desc A) (y++[true])
def overhead := 2*(desc A).length+3

theorem size (y : Bits) : (code A y).length = overhead A+y.length := by
  simp only [code,pair_length,List.length_append,List.length_cons,List.length_nil,overhead]
  omega

theorem injective : Function.Injective (code A) := by
  intro y z eq
  simp only [code,pair,List.append_cancel_left_eq,List.append_cancel_right_eq] at eq
  exact eq

theorem produce (y : Bits) : ∃ n : ℕ, 2^y.length≤n ∧ n.bits=y++[true] := by
  induction y with
  | nil => exact ⟨1,by simp,Nat.one_bits⟩
  | cons a y ih =>
    obtain ⟨n,b,e⟩ := ih
    have nz : n≠0 := ((Nat.two_pow_pos _).trans_le b).ne'
    rw [List.length_cons,pow_succ]
    cases a with
    | false => exact ⟨2*n,by omega,by rw [Nat.bit0_bits n nz,e];rfl⟩
    | true => exact ⟨2*n+1,by omega,by rw [Nat.bit1_bits,e];rfl⟩

theorem page (H : ℕ) (y : Bits) (l : (H+(desc A).length).size≤y.length) :
    ∃ pad≥H, Shore.page A pad=code A y := by
  obtain ⟨n,b,e⟩ := produce y
  have bound := (Nat.size_le.mp l).trans_le b
  refine ⟨n-(desc A).length,by omega,?_⟩
  have eq : (selfPadded (nativePackedCompilerTM A) (n-(desc A).length)).length=n := by
    rw [selfPadded,List.length_append,List.length_replicate]
    change (desc A).length+(n-(desc A).length)=n
    omega
  rw [Shore.page,selfPacket,eq,e];rfl

theorem card (n : ℕ) : (words n).card=2^n := by
  rw [words,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

def block (n : ℕ) := (words (n-overhead A)).image (code A)

private theorem proportion (n d : ℕ) (f : Bits → Bits) (hf : Function.Injective f)
    (sz : ∀ y, (f y).length=d+y.length) (l : d≤n) :
    let S := (words (n-d)).image f
    S⊆words n ∧ S.card=2^(n-d) ∧ S.card*2^d=(words n).card := by
  intro S
  have eq : S.card=2^(n-d) := by unfold S;rw [Finset.card_image_of_injective _ hf,card]
  refine ⟨?_,eq,?_⟩
  · intro z hit
    obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp hit
    have len := (words_iff _ _).mp t
    apply (words_iff _ _).mpr
    rw [sz,len,Nat.add_sub_of_le l]
  rw [eq,card,←pow_add,Nat.sub_add_cancel l]

theorem fraction (n : ℕ) (l : overhead A≤n) :
    block A n⊆words n ∧ (block A n).card=2^(n-overhead A) ∧
      (block A n).card*2^(overhead A)=(words n).card :=
  proportion n (overhead A) (code A) (injective A) (size A) l

private theorem reach (d q H : ℕ) (f : Bits → Bits) (g : ℕ → Bits)
    (h : ∀ y : Bits, q≤y.length → ∃ pad≥H, g pad=f y) :
    ∃ N, ∀ n≥N, d≤n ∧ ∀ z∈(words (n-d)).image f, ∃ pad≥H, g pad=z := by
  refine ⟨d+q,fun n l => ⟨by omega,?_⟩⟩
  intro z m
  obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp m
  have len := (words_iff _ _).mp k
  exact h y (by omega)

theorem each (H : ℕ) :
    ∃ N, ∀ n≥N, overhead A≤n ∧
      ∀ z∈block A n, ∃ pad≥H, Shore.page A pad=z :=
  reach (overhead A) (H+(desc A).length).size H (code A) (Shore.page A) (page A H)

end
end CoastlineQ.Own.Cylinder
#print axioms CoastlineQ.Own.Cylinder.page
#print axioms CoastlineQ.Own.Cylinder.fraction
#print axioms CoastlineQ.Own.Cylinder.each
