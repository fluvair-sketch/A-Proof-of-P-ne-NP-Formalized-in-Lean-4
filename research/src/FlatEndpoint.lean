import FourCorners

/-! # Equal physical lengths are an exact restriction, not an extra oracle

The compiler has to satisfy the explicit Rack contract. The all-resolution
assertion is an equivalent open condition, not a consequence of the small
controlled example. In particular the proof never copies a signature from
one layout into another.
-/
namespace FlatEndpoint
open PNP LivePairs LiveFork EqualReturn SixPorts SignedSweep Clockless Book
open scoped Classical
noncomputable section

variable (R : Rack)

def Clash (k : ℕ) := ∃ x y : Query, x.1=y.1 ∧ Forced x false ∧ Forced y true ∧
    (∀ a b, Physical (R.stage a x) (R.stage b y)) ∧
    (∀ a, view k (R.stage a x) = view k (R.stage a y)) ∧
    ∀ a b, script (width (R.stage a x)) = script (width (R.stage b y))

theorem exact : ArithmeticTransfer.SourceTransfer ↔ ∀ k, Clash R k := by
  constructor
  · intro h k
    obtain ⟨u,all⟩ := (criterion R).mp h
    obtain ⟨n,t,size,proof⟩ := all k 1
    obtain ⟨i,l⟩ := Orbit.both_bits t size false
    obtain ⟨j,r⟩ := Orbit.both_bits t size true
    refine ⟨t.parent i,t.parent j,rfl,l ▸ t.forced i,r ▸ t.forced j,
      proof.2.1 i j,?_,proof.2.2.1 i j⟩
    exact fun a => (OnePoint.entry_eq k _ _).mp
      ((proof.1 i a k le_rfl).trans (proof.1 j a k le_rfl).symm)
  · intro h
    apply levels.mpr
    intro k
    obtain ⟨x,y,_,a,b,_,e,_⟩ := h k
    let trial := R.stage (some false)
    have ok : yes (trial x) := (transport R a _).mpr ((a.2 false).mpr rfl)
    have no : ¬yes (trial y) := fun g => Bool.false_ne_true ((b.2 false).mp ((transport R b _).mp g))
    exact ⟨(trial x,trial y),⟨ok,no⟩,e (some false)⟩

/-- The reader can have the common raw formula, the entire instruction
word, all sizes and the three roles. Even uncomputable processing of just
that information cannot return both forced directions. -/
def publicShape (p : Query) := (p.1,sizes p,script (width p))

theorem impossible {x y : Query} (f : Forced x false) (g : Forced y true) (h : x.1=y.1) :
    let px := fun a => publicShape (R.stage a x)
    let py := fun a => publicShape (R.stage a y)
    px = py ∧ ∀ read : (Role → (PNP.PrefixLanguage.Word × List ℕ × List Move)) → Bool,
      ¬ (read px = false ∧ read py = true) := by
  have same (a) : publicShape (R.stage a x) = publicShape (R.stage a y) := by
    have eq := R.fixed x y false true f g h a a
    have src := (lengths eq).1
    exact Prod.ext src (Prod.ext (length_blind eq id) (congrArg script (same_schedule src)))
  have full := funext same
  refine ⟨full,?_⟩
  intro read bad
  exact Bool.false_ne_true (bad.1.symm.trans ((congrArg read full).trans bad.2))

/-- The resistance is in the signed transport, not in elapsed time. -/
theorem signed {x y : Query} (f : Forced x false) (g : Forced y true) (h : x.1=y.1)
    (trial : Bool) :
    let p := R.stage (some trial) x
    let q := R.stage (some trial) y
    script (width p) = script (width q) ∧
    ∀ c d, valid p c → valid q d → diff c none ≠ diff d none := by
  have e := R.fixed x y false true f g h (some trial) (some trial)
  refine ⟨congrArg script (same_schedule (lengths e).1),?_⟩
  intro c d l r
  have a := (orientation l).trans ((signals R f).2 trial)
  have b := (orientation r).trans ((signals R g).2 trial)
  exact fun eq => (by cases trial <;> decide : decide (trial=false) ≠ decide (trial=true))
    (a.symm.trans (eq.trans b))

theorem only_if_established (h : ∀ k, Clash R k) :
    ArithmeticTransfer.SourceTransfer ∧ Complexity.P ≠ Complexity.NP := by
  have src := (exact R).mpr h
  exact ⟨src,ArithmeticTransfer.separation_of_transfer src⟩
end
end FlatEndpoint
