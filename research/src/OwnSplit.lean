import OwnDecoder

/-! Two shared decoders for a rectangular range of constant targets.
The high decoder reads every high bit of the input, including bits
above the target range. Such inputs cannot wrap into the table. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.CircuitCode
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C D : RawCircuit} {w b n : ℕ} {f : X → ℕ}

theorem Field.lowPart (a : Field S C w f) (l : b ≤ w) :
    Field S C b (fun x => f x % 2^b) := by
  refine ⟨fun x => Nat.mod_lt _ (Nat.two_pow_pos _),?_⟩
  intro i lt
  apply (a.reads i (lt.trans_le l)).change
  intro x
  have divides : 2^i * 2 ∣ 2^b := by
    rw [←pow_succ]
    exact pow_dvd_pow 2 lt
  unfold Digit
  rw [←Nat.mod_mul_right_div_self (f x % 2^b) (2^i) 2,
    Nat.mod_mod_of_dvd _ divides,Nat.mod_mul_right_div_self]

theorem Field.highPart (a : Field S C w f) (l : b ≤ w) :
    Field S C (w-b) (fun x => f x / 2^b) := by
  constructor
  · intro x
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [←pow_add,Nat.sub_add_cancel l]
    exact a.fit x
  intro i lt
  apply (a.reads (b+i) (by omega)).change
  intro x
  simp only [Digit,Nat.div_div_eq_div_mul,pow_add]

structure Grid (S : Inputs X) (C : RawCircuit) (b : ℕ) (f : X → ℕ) : Prop where
  highEq : ∀ j<2^b+2, Has S C (fun x => f x / 2^b = j)
  highLe : ∀ j<2^b+2, Has S C (fun x => f x / 2^b ≤ j)
  lowEq : ∀ j<2^b, Has S C (fun x => f x % 2^b = j)
  lowLe : ∀ j<2^b, Has S C (fun x => f x % 2^b ≤ j)

namespace Grid

theorem keep (g : Grid S C b f) (more : More S C D n) : Grid S D b f :=
  ⟨fun j p => more.keep (g.highEq j p),fun j p => more.keep (g.highLe j p),
    fun j p => more.keep (g.lowEq j p),fun j p => more.keep (g.lowLe j p)⟩

private theorem target {u : ℕ} (h : u<2^(b+b)+2^(b+1)) : u/2^b < 2^b+2 := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [Nat.add_mul,Nat.mul_comm 2 (2^b)]
  rw [pow_add,pow_succ] at h
  exact h

private theorem equal (x u d : ℕ) : x/d=u/d ∧ x%d=u%d ↔ x=u := by
  constructor
  · rintro ⟨q,r⟩
    calc
      x = d*(x/d)+x%d := (Nat.div_add_mod x d).symm
      _ = d*(u/d)+u%d := by rw [q,r]
      _ = u := Nat.div_add_mod u d
  · rintro rfl
    exact ⟨rfl,rfl⟩

private theorem compare (x u d : ℕ) (pos : 0<d) :
    x/d ≤ u/d ∧ (x/d=u/d → x%d ≤ u%d) ↔ x ≤ u := by
  have hx := Nat.div_add_mod x d
  have hu := Nat.div_add_mod u d
  constructor
  · rintro ⟨top,low⟩
    rcases lt_or_eq_of_le top with lt|same
    · exact ((Nat.div_lt_iff_lt_mul pos).mp lt).le.trans (Nat.div_mul_le_self u d)
    have r := low same
    rw [same] at hx
    omega
  · intro h
    refine ⟨Nat.div_le_div_right h,?_⟩
    intro same
    rw [same] at hx
    omega

theorem eq_one (g : Grid S C b f) (u : ℕ) (h : u<2^(b+b)+2^(b+1)) :
    Calc S C 1 (fun x => f x=u) :=
  ((g.highEq _ (target h)).calc.and (g.lowEq _ (Nat.mod_lt u (Nat.two_pow_pos _))).calc).adjust
    le_rfl (fun x => equal (f x) u _)

theorem le_two (g : Grid S C b f) (u : ℕ) (h : u<2^(b+b)+2^(b+1)) :
    Calc S C 2 (fun x => f x≤u) :=
  ((g.highLe _ (target h)).calc.and
    ((g.highEq _ (target h)).calc.imp (g.lowLe _ (Nat.mod_lt u (Nat.two_pow_pos _))).calc)).adjust
      le_rfl (fun x => compare (f x) u _ (Nat.two_pow_pos _))

theorem eq (g : Grid S C b f) (u : ℕ) (h : u<2^(b+b)+2^(b+1)) :
    Calc S C 8 (fun x => f x=u) := (g.eq_one u h).raise (by decide)

theorem le (g : Grid S C b f) (u : ℕ) (h : u<2^(b+b)+2^(b+1)) :
    Calc S C 8 (fun x => f x≤u) := (g.le_two u h).raise (by decide)

end Grid

/-- Two tables of lengths d and d+2, where d=2^b. Their input
widths add to w, and cumulative comparisons share the equality gates. -/
theorem grid_small (wf : C.TopologicallyWellFormed S.w) (a : Field S C w f) {b : ℕ} (l : b≤w) :
    ∃ D, More S C D (2*w+6*2^b+8) ∧ Grid S D b f := by
  obtain ⟨D,first,lo⟩ := decode wf (a.lowPart l) (2^b)
  obtain ⟨E,second,loLe⟩ := series _ (2^b) lo first.top
  obtain ⟨F,third,hi⟩ := decode second.top ((a.highPart l).keep (first.trans second)) (2^b+2)
  obtain ⟨G,last,hiLe⟩ := series _ (2^b+2) hi third.top
  refine ⟨G,(((first.trans second).trans third).trans last).le (by omega),?_⟩
  exact ⟨fun j p => last.keep (hi j p),hiLe,
    fun j p => last.keep (third.keep (second.keep (lo j p))),
    fun j p => last.keep (third.keep (loLe j p))⟩

theorem grid (wf : C.TopologicallyWellFormed S.w) (a : Field S C w f) {b : ℕ} (l : b≤w) :
    ∃ D, More S C D (32*(w+2^b+1)) ∧ Grid S D b f := by
  obtain ⟨D,e,g⟩ := grid_small wf a l
  exact ⟨D,e.le (by omega),g⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.Grid.keep
#print axioms CoastlineQ.Own.Bus.Grid.eq
#print axioms CoastlineQ.Own.Bus.Grid.le
#print axioms CoastlineQ.Own.Bus.grid_small
#print axioms CoastlineQ.Own.Bus.grid
