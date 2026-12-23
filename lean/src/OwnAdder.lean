import OwnDecoder

/-! A full adder on the original wire numbers. At each digit the
two input bits' XOR is available to both the sum and carry gates.
All emitted low digits survive the construction of the higher part.
For complementation a single false wire supplies the unused high bits. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C : RawCircuit} {f g c : X → ℕ} {w : ℕ}

private theorem prepend_bit (high : Field S C w g) (bit : Has S C (Digit f 0))
    (half : ∀ x, f x / 2 = g x) : Field S C (w+1) f := by
  constructor
  · intro x
    rw [pow_succ]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mp
    rw [half]
    exact high.fit x
  intro i lt
  cases i with
  | zero => exact bit
  | succ i =>
    apply (high.reads i (by omega)).change
    intro x
    unfold Digit
    rw [← half x, Nat.div_div_eq_div_mul, pow_succ']

private theorem zero_field (wf : C.TopologicallyWellFormed S.w) (w : ℕ) :
    ∃ D, More S C D 1 ∧ Field S D w (fun _ => 0) := by
  obtain ⟨D,d,fals⟩ := (constant S C False).make wf
  refine ⟨D,d,fun _ => Nat.two_pow_pos w,fun i _ => fals.change ?_⟩
  simp [Digit]

private theorem full_adder (wf : C.TopologicallyWellFormed S.w)
    (a : Has S C (fun x => f x = 1)) (b : Has S C (fun x => g x = 1))
    (carry : Has S C (fun x => c x = 1))
    (ha : ∀ x, f x ≤ 1) (hb : ∀ x, g x ≤ 1) (hc : ∀ x, c x ≤ 1) :
    ∃ D, More S C D 13 ∧
      Has S D (fun x => (f x + g x + c x) % 2 = 1) ∧
      Has S D (fun x => (f x + g x + c x) / 2 = 1) := by
  have diff : Calc S C 5 (fun x => f x ≠ g x) := by
    apply ((a.calc.and b.calc.neg).or (a.calc.neg.and b.calc)).adjust le_rfl
    intro x
    have := ha x
    have := hb x
    omega
  obtain ⟨D,d,ab⟩ := diff.make wf
  have cin := d.keep carry
  have low : Calc S D 5 (fun x => (f x + g x + c x) % 2 = 1) := by
    apply ((ab.calc.and cin.calc.neg).or (ab.calc.neg.and cin.calc)).adjust le_rfl
    intro x
    have := ha x
    have := hb x
    have := hc x
    omega
  have next : Calc S D 3 (fun x => (f x + g x + c x) / 2 = 1) := by
    apply (((d.keep a).calc.and (d.keep b).calc).or (ab.calc.and cin.calc)).adjust le_rfl
    intro x
    have := ha x
    have := hb x
    have := hc x
    omega
  obtain ⟨E,e,u⟩ := low.make d.top
  obtain ⟨F,r,v⟩ := next E _ e
  exact ⟨F,(d.trans e).trans r,r.keep u,v⟩

private theorem add_carry (wf : C.TopologicallyWellFormed S.w)
    (a : Field S C w f) (b : Field S C w g)
    (carry : Has S C (fun x => c x = 1)) (hc : ∀ x, c x ≤ 1) :
    ∃ D, More S C D (13*w) ∧ Field S D (w+1) (fun x => f x + g x + c x) := by
  induction w generalizing C f g c with
  | zero =>
    have eq (x) : f x + g x + c x = c x := by
      have h := a.fit x
      have k := b.fit x
      rw [pow_zero] at h k
      omega
    refine ⟨C,More.refl S wf,?_,?_⟩
    · intro x
      rw [eq]
      exact Nat.lt_succ_of_le (hc x)
    intro i l
    apply carry.change
    intro x
    have := hc x
    simp only [Digit, show i = 0 by omega, eq, pow_zero, Nat.div_one]
    omega
  | succ w ih =>
    have fa : Has S C (fun x => f x % 2 = 1) := by
      apply (a.reads 0 (Nat.succ_pos _)).change
      simp [Digit]
    have gb : Has S C (fun x => g x % 2 = 1) := by
      apply (b.reads 0 (Nat.succ_pos _)).change
      simp [Digit]
    obtain ⟨D,d,bit,cout⟩ := full_adder wf fa gb carry (fun _ => by omega) (fun _ => by omega) hc
    obtain ⟨E,e,high⟩ := ih d.top (a.half.keep d) (b.half.keep d) cout
      (fun x => by have := hc x; omega)
    refine ⟨E,(d.trans e).le (by omega),prepend_bit high ?_ ?_⟩
    · apply (e.keep bit).change
      intro x
      simp only [Digit, pow_zero, Nat.div_one]
      omega
    intro x
    omega

theorem plus (wf : C.TopologicallyWellFormed S.w) (a : Field S C w f) (b : Field S C w g) :
    ∃ D, More S C D (32*(w+1)) ∧ Field S D (w+1) (fun x => f x + g x) := by
  obtain ⟨D,d,z⟩ := (constant S C (0 = (1:ℕ))).make wf
  obtain ⟨E,e,out⟩ := add_carry (c := fun _ => 0) d.top (a.keep d) (b.keep d) z
    (fun _ => Nat.zero_le _)
  exact ⟨E,(d.trans e).le (by omega),out⟩

private theorem flip_digit (l a : ℕ) :
    2^(l+1) - 1 - a % 2^(l+1) = 2*(2^l - 1 - (a/2) % 2^l) + (1 - a%2) := by
  rw [pow_succ', Nat.mod_mul]
  have := Nat.mod_lt (a/2) (Nat.two_pow_pos l)
  omega

theorem complement (wf : C.TopologicallyWellFormed S.w) (a : Field S C w f)
    {l : ℕ} (h : l ≤ w) :
    ∃ D, More S C D (4*(w+1)) ∧ Field S D w (fun x => 2^l - 1 - f x % 2^l) := by
  induction l generalizing w f with
  | zero =>
    obtain ⟨D,d,out⟩ := zero_field (S := S) wf w
    exact ⟨D,d.le (by omega),by simpa only [pow_zero,Nat.sub_self,Nat.zero_sub] using out⟩
  | succ l ih =>
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨D,d,high⟩ := ih a.half (Nat.le_of_succ_le_succ h)
      obtain ⟨E,e,bit⟩ := (d.keep (a.reads 0 (Nat.succ_pos _))).calc.neg.make d.top
      refine ⟨E,(d.trans e).le (by omega),prepend_bit (high.keep e) ?_ ?_⟩
      · apply bit.change
        intro x
        simp only [Digit, pow_zero, Nat.div_one, flip_digit]
        omega
      intro x
      rw [flip_digit]
      omega

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.plus
#print axioms CoastlineQ.Own.Bus.complement
