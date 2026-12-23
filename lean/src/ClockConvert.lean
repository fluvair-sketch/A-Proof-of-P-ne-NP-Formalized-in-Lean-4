import ClockPhase

/-! Which extra data make the clock conversion reversible after a
one-bit readout? Exactly the bit specifying the exceptional address.
A second native 13b port supplies it without storing an address or
introducing a second pass. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Stars (W)
open Thread (Built Strong ports allowed marked)
open Weave.OddCube (Corner origin)
open scoped Classical
noncomputable section

def switch (s : Bool) : Bool ≃ Bool where
  toFun b := b ^^ s
  invFun b := b ^^ s
  left_inv b := by cases b <;> cases s <;> rfl
  right_inv b := by cases b <;> cases s <;> rfl

theorem bit_equiv (f : Bool ≃ Bool) (b : Bool) : f b=(b ^^ f false) := by
  have ne : f false ≠ f true := f.injective.ne Bool.false_ne_true
  cases b
  · exact (Bool.false_xor _).symm
  · cases e : f false <;> cases h : f true <;> simp_all

def descent {U : Type} (x y : W) (i : Corner) (w : Window) (report : W → U) :=
  ∃ D : U → (Bool ≃ Bool), ∀ a ∈ ports x,
    D (report a) (elapsedBit y a w i) = alarmBit y a w i

def separates {U : Type} (x y : W) (report : W → U) :=
  ∃ d : U → Bool, ∀ a ∈ ports x, d (report a) = marked y a

theorem classify {x y : W} (b : Built x y) (w : Window) (i : Corner)
    {U : Type} (report : W → U) :
    descent x y i w report ↔ w.shift=false ∨ separates x y report := by
  constructor
  · rintro ⟨D,all⟩
    cases s : w.shift
    · exact Or.inl rfl
    · refine Or.inr ⟨fun r => D r false,fun a q => ?_⟩
      have e := phase_law b a w i
      rw [s,Bool.and_true,← all a q,bit_equiv] at e
      exact ((by decide : ∀ u v : Bool, v=((u ^^ v) ^^ u)) _ _).trans e
  · rintro (empty|⟨d,reads⟩)
    · refine ⟨fun _ => Equiv.refl _,fun a _ => ?_⟩
      have e := phase_law b a w i
      rw [empty,Bool.and_false] at e
      exact (by decide : ∀ u v : Bool, (u ^^ v)=false → v=u) _ _ e
    · refine ⟨fun r => switch (d r && w.shift),fun a q => ?_⟩
      change (elapsedBit y a w i ^^ (d (report a) && w.shift))=_
      rw [reads _ q,← phase_law b a w i]
      exact (by decide : ∀ u v : Bool, (v ^^ (u ^^ v))=u) _ _

theorem insufficient {x y h : W} (b : Built x y) (u : Shores.hole y h)
    {U : Type} {report : W → U} (eq : report h=report (Thread.flip h)) :
    ¬separates x y report := by
  rintro ⟨d,all⟩
  have v := Thread.partner b u
  have f := all h (allowed.mpr ((b.2.1 _).mp u.1))
  have g := all (Thread.flip h) (allowed.mpr ((b.2.1 _).mp v.1))
  rw [eq,marked,decide_eq_true u] at f
  rw [marked,decide_eq_false (fun miss => miss.2 v.2)] at g
  exact Bool.false_ne_true (g.symm.trans f)

theorem one_bit {x y : W} (b : Built x y) (w : Window) (i : Corner) :
    (descent x y i w (fun _ => ()) ↔ w.shift=false) ∧
    descent x y i w (marked y) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  rw [classify b,classify b]
  exact ⟨or_iff_left (insufficient b u rfl),Or.inr ⟨id,fun _ _ => rfl⟩⟩

theorem low {x y : W} (b : Strong x y) (w : Window) (i : Corner) :
    descent x y i w (Thread.reports 2 y) ↔ w.shift=false := by
  obtain ⟨h,u,_⟩ := Thread.unique b.1
  have p := allowed.mpr ((b.1.2.1 _).mp u.1)
  rw [classify b.1]
  exact or_iff_left (insufficient b.1 u (congrArg Prod.snd
    (Thread.partners_indistinguishable b p)))

def adjacent : Corner := K15Code.name false false true
def pairRead (y a : W) (b : Bool) := (verdict y a b origin,verdict y a b adjacent)

theorem pair_form {x y : W} (ok : Built x y) (a : W) (b : Bool) :
    pairRead y a b = (marked y a && b, marked y a && !b) := by
  rw [pairRead,orig ok]
  obtain ⟨h,u,_⟩ := Thread.unique ok
  rw [verdict,word_form ok u,marked,Thread.singleton ok u]
  by_cases e : a=h
  · simp only [e,ite_true,decide_true,Bool.true_and]
    cases b <;> decide
  · simp [e]
    decide

theorem from_pair {x y : W} (ok : Built x y) (a : W) (b : Bool) :
    ((pairRead y a b).1 ^^ (pairRead y a b).2)=marked y a := by
  rw [pair_form ok]
  cases marked y a <;> cases b <;> rfl

def permute (s : Bool) (z : Bool × Bool) := if s then z.swap else z
theorem undo (s : Bool) : Function.Involutive (permute s) := by
  rintro ⟨l,r⟩;cases s <;> rfl

/-- A permutation of two *reported bits* only. No change to the
ordinary one-pass incidence, witness, or history. -/
theorem two_bits {x y : W} (ok : Built x y) (a : W) (w : Window) :
    permute w.shift (pairRead y a (oddBit w.elapsed)) =
      pairRead y a (oddBit w.remaining) ∧
    permute w.shift (pairRead y a (oddBit w.remaining)) =
      pairRead y a (oddBit w.elapsed) := by
  rw [pair_form ok,pair_form ok,← w.phase]
  cases marked y a <;> cases oddBit w.elapsed <;> cases oddBit w.remaining <;> exact ⟨rfl,rfl⟩

theorem ask_once {x y : W} (ok : Built x y) (w : Window) (i : Corner) :
    descent x y i w (fun a => pairRead y a (oddBit w.elapsed)) := by
  rw [classify ok]
  exact Or.inr ⟨fun z => z.1 ^^ z.2,fun _ _ => from_pair ok _ _⟩

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.classify
#print axioms BarrierRoundTrip.Preset.one_bit
#print axioms BarrierRoundTrip.Preset.low
#print axioms BarrierRoundTrip.Preset.from_pair
#print axioms BarrierRoundTrip.Preset.two_bits
