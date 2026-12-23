import Gear
import DualTransport

/-! # A nonconstant rotating experiment with an exact obstruction to lifting

These are actual legal observation coordinates, but only a selected family.
The complete level has many additional probes, including a joint lookup.
-/
namespace WorkingWheel
open LivePairs LiveFork FixedTests PNP DescentLaw Dilation Gear GearArithmetic
open PNP.PrefixLanguage (Word)
open scoped Classical

/-- Same logical board, alternating every two logical places. -/
def tape : Word := [false,false,true,false]
def L (i : ℕ) := atTime i tape []
def R (i : ℕ) := atTime i tape [false,false]
def middle (i : ℕ) := atTime i tape [false]

theorem left_mem (i) : L i ∈ sample i :=
  ⟨tape,[],by decide,by decide,⟨tape,rfl⟩,rfl⟩
theorem right_mem (i) : R i ∈ sample i :=
  ⟨tape,[false,false],by decide,by decide,⟨[true,false],rfl⟩,rfl⟩
theorem mid_mem (i) : middle i ∈ sample i :=
  ⟨tape,[false],by decide,by decide,⟨[false,true,false],rfl⟩,rfl⟩

theorem arms (i) : Forced (L i) false ∧ Forced (R i) true := by
  exact ⟨forces (s:=tape) (p:=[]) (b:=false) ⟨[false,true,false],rfl⟩ _,
    forces (s:=tape) (p:=[false,false]) (b:=true) ⟨[false],rfl⟩ _⟩

theorem old (i) : report i (L i) = 0 ∧ report i (R i) = 0 ∧ report i (middle i) = width i := by
  simp [L,R,middle,phase _ tape _ (by decide)]

theorem nontrivial (i) : Clash (sample i) (report i) ∧
    ∃ x ∈ sample i, ∃ y ∈ sample i, report i x ≠ report i y := by
  obtain ⟨l,r,m⟩ := old i
  exact ⟨⟨_,left_mem i,_,right_mem i,(arms i).1,(arms i).2,l.trans r.symm⟩,
    _,left_mem i,_,mid_mem i,by rw [l,m];exact (pos i).ne⟩

/-- First show the new probe really separates the old two marks. -/
theorem repair (i) : report (i+1) (L i) = 0 ∧ report (i+1) (R i) = 2*width i := by
  have div : period (i+1) ∣ tape.length * width i := by
    rw [next_period,period,show tape.length = 4 by rfl]
    exact dvd_of_eq (by ring)
  have bound : 2 * width i < period (i+1) := by
    rw [next_period,period];have := pos i;omega
  rw [L,R,raw,raw,reduce _ _ _ (modulus_pos _) div,reduce _ _ _ (modulus_pos _) div]
  exact ⟨by simp, Nat.mod_eq_of_lt bound⟩

/-- The new coordinate is kept, not forbidden. After translation it no
longer separates the two images. The middle mark still carries a different value. -/
theorem turn (i : ℕ) :
    (L i).1 = (R i).1 ∧
    report (i+1) (L i) ≠ report (i+1) (R i) ∧
    expand (L i) = L (i+1) ∧ expand (R i) = R (i+1) ∧
    report (i+1) (expand (L i)) = report (i+1) (expand (R i)) ∧
    report (i+1) (expand (middle i)) ≠ report (i+1) (expand (L i)) ∧
    Forced (expand (L i)) false ∧ Forced (expand (R i)) true := by
  obtain ⟨l,r,m⟩ := old (i+1)
  obtain ⟨a,b⟩ := repair i
  have e : expand (L i) = L (i+1) := tick i _ _
  have f : expand (R i) = R (i+1) := tick i _ _
  have u : expand (middle i) = middle (i+1) := tick i _ _
  have ne : report (i+1) (L i) ≠ report (i+1) (R i) := by
    rw [a,b];exact (Nat.mul_pos (show 0<2 by decide) (pos _)).ne
  refine ⟨rfl,ne,e,f,?_,?_,?_,?_⟩
  · rw [e,f,l,r]
  · rw [u,e,m,l];exact (pos _).ne'
  · rw [e];exact (arms _).1
  · rw [f];exact (arms _).2

/-- If j is an old binary dial, the next report contains enough information
to track the translated old query. All fixed clock exponents are allowed. -/
theorem accumulated (i : ℕ) (m d : ℕ) (div : m ∣ period (i+1)) :
    ∃ D : ℕ → ℕ, ∀ q ∈ sample i,
    NativeClock.dial m d (packed (expand q)) = D (report i q) := by
  obtain ⟨read,h⟩ := all_powers (i+1) div d
  exact ⟨fun a => read (a*2),fun q hq => (h _).symm.trans (congrArg read (transfer _ _ hq))⟩

/-- In any finite replay the same signed table is kept. The observation
partition on the image is isomorphic to the old one, not just coarser. -/
theorem exact_loss {I : Type} [Fintype I] (i : ℕ) (q : I → Query)
    (inside : ∀ j, q j ∈ sample i) (f : I → ℚ) :
    Pooled.loss (fun j => report (i+1) (expand (q j))) f = Pooled.loss (fun j => report i (q j)) f := by
  apply le_antisymm
  · exact DualTransport.loss_mono _ _ (fun a b => (exact_partition _ _ _ (inside a) (inside b)).mp) _
  · exact DualTransport.loss_mono _ _ (fun a b => (exact_partition _ _ _ (inside a) (inside b)).mpr) _

/-- One fixed joint polynomial-time test still distinguishes the forced
orientations of ALL boards in this experiment, at ALL stages. -/
theorem joint : ∃ K, ∀ k ≥ K, ∀ i, ∀ q ∈ sample i, ∀ b, Forced q b →
    ∀ r ∈ sample i, Forced r (!b) → view k q ≠ view k r := by
  obtain ⟨K,cap⟩ := (FixedTests.test_iff _).mp Lookup.poly
  refine ⟨K,?_⟩
  intro k le i q hq b fq r hr fr e
  obtain ⟨s,p,_,_,_,rfl⟩ := hq
  obtain ⟨a,v,_,_,_,rfl⟩ := hr
  have sameTest := (cap.mono le).constant_on_types (u:=packed (atTime i s p))
    (v:=packed (atTime i a v)) e
  have neq : b = true ↔ (!b) = true :=
    (Lookup.reads (spread (gap i) s) _ b fq).symm.trans
      ((decide_eq_decide.mp sameTest).trans (Lookup.reads _ _ _ fr))
  cases b <;> simp at neq
end WorkingWheel
