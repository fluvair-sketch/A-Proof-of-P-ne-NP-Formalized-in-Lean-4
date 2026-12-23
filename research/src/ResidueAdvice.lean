import ResidueComplement

/-! Transfer the all-length result from the simultaneous menu to
arbitrary ordinary FP preprocessing, all oracle deciders on the
project's machine, and arbitrary polynomial length advice. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open OracleControl (serial time)
open Expo (widthSet)
variable {n : ℕ}
def strong (A : BooleanOracle) := ∀ n, ripe n → hard n A
def misses (A : BooleanOracle) (D : Spec) (n : ℕ) (a : W) :=
  (widthSet n).filter fun x =>
    test D.verifier A (input D x a)≠odd A x

theorem format (D : Spec) :
    ∃ K, ∀ n≥K, ripe n ∧ ∀ a : W, a.length≤D.hi.eval n →
      descriptor D a∈options n ∧
      ∀ x : W, x.length=n → time D.verifier (input D x a).length≤budget n := by
  let q := Polynomial.C (2*serial D+2)+D.hi
  obtain ⟨v,k⟩ := roomy q
  obtain ⟨p,h⟩ := Cobham.output_length_poly_of_mem_FP (OracleControl.size_fp D).mem_FP
  obtain ⟨w,u⟩ := roomy p
  obtain ⟨j,c⟩ := later
  refine ⟨j+v+w,fun n t => ⟨c _ (by omega),fun a l => ⟨?_,?_⟩⟩⟩
  · have r := k n (by omega)
    have f := (size_info (c n (by omega))).2.2.2.1
    rw [option,descriptor,pair_length,List.length_replicate]
    simp only [q,Polynomial.eval_add,Polynomial.eval_C] at r
    omega
  intro x b
  subst n
  have s := h x
  rw [List.length_replicate] at s
  exact (OracleControl.ceiling (D:=D) (x:=x) l).trans
    (s.trans (u _ (by omega)))

theorem each_machine (h : strong A) (D : Spec) :
    ∃ K, ∀ n≥K, ∀ a : W, a.length≤D.hi.eval n →
      2^n < 8*(misses A D n a).card := by
  obtain ⟨k,p⟩ := format D
  refine ⟨k,fun n t a l => ?_⟩
  obtain ⟨q,e⟩ := (p n t).2 a l
  have b := h n (p n t).1 _ q
  apply b.trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (word n)
  · intro i m
    have s := (mem_filter.mp m).2
    rw [exact D (word n i) a (e _ (width _ _))] at s
    exact mem_filter.mpr ⟨Expo.mem.mpr (width _ _),s⟩
  exact fun _ _ _ _ u => (numbering n).injective (Subtype.ext u)

def wrong (A : BooleanOracle) (V : Language) (g : W → W) (n : ℕ) (a : W) :=
  (widthSet n).filter fun x => ¬(g (pair x a)∈V ↔ x∈language A)

theorem advised (h : strong A) {V : Language} (v : V∈det A) {g : W → W}
    (u : g∈FP) (p : Polynomial ℕ) :
    ∃ K, ∀ n≥K, ∀ a : W, a.length≤p.eval n →
      2^n < 8*(wrong A V g n a).card := by
  obtain ⟨j,t⟩ := OracleControl.from_det A v
  let D : Spec := ⟨j,⟨g,u⟩,0,p⟩
  obtain ⟨k,s⟩ := each_machine h D
  refine ⟨k,fun n l a r => ?_⟩
  apply (s n l a r).trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x b
  obtain ⟨y,e⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨y,fun f => e (Bool.eq_iff_iff.mpr ((t _).trans f))⟩

def advice (A : BooleanOracle) : Set Language :=
  {L | ∃ V∈det A, ∃ p : Polynomial ℕ, ∃ a : ℕ → W, (∀ n, (a n).length≤p.eval n) ∧
      ∀ x : W, pair x (a x.length)∈V ↔ x∈L}

theorem lost (h : strong A) : language A∉advice A := by
  rintro ⟨V,v,p,a,r,m⟩
  obtain ⟨k,t⟩ := advised h v id_mem_FP p
  have e := t k le_rfl (a k) (r k)
  have o : wrong A V id k (a k) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x u
    rw [← Expo.mem.mp u]
    exact not_not.mpr (m _)
  rw [o,card_empty,mul_zero] at e
  exact Nat.not_lt_zero _ e

end
end KnotRoundTrip.Next.Residue
