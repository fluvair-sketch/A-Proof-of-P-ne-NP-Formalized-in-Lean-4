import FiberThreshold

/-! Distinguish a whole fibre of witnesses from a single witness,
a marked vacancy, and the other endpoint of a seam. A directed escape
is a live address with an empty destination. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Stars (W live vertex edge)
open scoped Classical
noncomputable section

def escapes (y : W) (R : W → W) (a : W) := live y a ∧ ¬live y (R a)
def creates (y : W) (R : W → W) (a : W) :=
  vertex y a ∧ ¬live y a ∧ live y (R a)

def legal (y : W) (R : W → W) := ∀ a, vertex y (R a) ↔ vertex y a
def carries (y : W) (R : W → W) := ∀ a, live y a → live y (R a)

theorem valid_live {y a : W} (p : live y a) : vertex y a := by
  obtain ⟨w,h⟩ := p;exact h.1

theorem preserves_vertices (y : W) : legal y flip := by
  intro a;rw [Stars.vertex,len_flip,Stars.vertex]

theorem escapes_iff {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (R : W → W) (l : legal y R) (a : W) :
    escapes y R a ↔ a ≠ h ∧ R a=h := by
  constructor
  · rintro ⟨yes,no⟩
    have v : Shores.hole y (R a) := ⟨(l a).mpr (valid_live yes),no⟩
    exact ⟨fun eq => u.2 (eq ▸ yes),(unique b).unique v u⟩
  · rintro ⟨ne,e⟩
    have valid := (l a).mp (e.symm ▸ u.1)
    exact ⟨Classical.byContradiction fun no => ne ((unique b).unique ⟨valid,no⟩ u),
      e.symm ▸ u.2⟩

theorem exactly_one {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (R : W ≃ W) (l : legal y R) (move : R h ≠ h) :
    (∃! a, escapes y R a) ∧ (∃! a, creates y R a) := by
  have ne : R.symm h ≠ h := fun eq =>
    move ((congrArg R eq.symm).trans (R.apply_symm_apply _))
  have dest : live y (R h) := by
    by_contra no
    exact move ((unique b).unique ⟨(l _).mpr u.1,no⟩ u)
  refine ⟨⟨R.symm h,(escapes_iff b u R l _).mpr ⟨ne,R.apply_symm_apply _⟩,?_⟩,
    ⟨h,⟨u.1,u.2,dest⟩,fun a h' => (unique b).unique ⟨h'.1,h'.2.1⟩ u⟩⟩
  intro a h'
  exact (R.eq_symm_apply).mpr ((escapes_iff b u R l _).mp h').2

/-- A faithful transport of nonempty fibres around the loop forces a
fixed vacancy. A requirement that the vacancy move must be justified
independently of witness-preservation. -/
theorem carries_iff {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (R : W ≃ W) (l : legal y R) : carries y R ↔ R h=h := by
  constructor
  · intro pass
    by_contra move
    obtain ⟨a,p,_⟩ := (exactly_one b u R l move).1
    exact p.2 (pass a p.1)
  · intro fixed a yes
    by_contra no
    obtain ⟨ne,e⟩ := (escapes_iff b u R l a).mp ⟨yes,no⟩
    exact ne (R.injective (e.trans fixed.symm))

theorem directed {x y h : W} (b : Built x y) (u : Shores.hole y h) (a : W) :
    (escapes y flip a ↔ a=flip h) ∧ (creates y flip a ↔ a=h) := by
  have crossing := partner b u
  constructor
  · rw [escapes_iff b u _ (preserves_vertices y)]
    exact ⟨fun t => (twice _).symm.trans (congrArg flip t.2),
      fun e => by subst a;exact ⟨free (pos b u),twice h⟩⟩
  · exact ⟨fun t => (unique b).unique ⟨t.1,t.2.1⟩ u,
      fun e => by subst a;exact ⟨u.1,u.2,crossing.2⟩⟩

/-- The source addresses are disjoint stars. Preserving one *particular*
witness is strictly more restrictive than preserving nonemptiness. -/
theorem fixed_witness {y a w : W} (e : edge y a w) {p : W} :
    edge y p w ↔ p=a := ⟨fun h => Stars.star h e,fun h => h.symm ▸ e⟩

theorem one_fibre {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    (∃ w, edge y (flip h) w) ∧
    (∀ w, edge y (flip h) w → ∀ v, ¬edge y (flip (flip h)) v) ∧
    (∀ a, live y a → a ≠ flip h → ∃ v, edge y (flip a) v) ∧
    (∀ a w, edge y a w → ¬edge y (flip a) w) := by
  refine ⟨(partner b u).2,?_,?_,?_⟩
  · intro _ _ v;rw [twice];exact fun incoming => u.2 ⟨v,incoming⟩
  · intro a yes other
    exact Classical.byContradiction fun no => other ((directed b u _).1.mp ⟨yes,no⟩)
  · intro a w hit same
    have len := (b.2.1 a).mp hit.1
    exact free (by rw [len,Shores.span];omega) ((fixed_witness hit).mp same)

/-- No statement about P is needed for this directed obstruction.
If the original witness has nowhere to arrive, then for any two
intermediate notions of successful passage some step loses it. -/
theorem first_loss {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (w : W) (hit : edge y (flip h) w) (passed returned : Prop) :
    (edge y (flip h) w ∧ ¬passed) ∨ (passed ∧ ¬returned) ∨
    (returned ∧ ¬∃ v, edge y (flip (flip h)) v) := by
  by_cases p : passed
  · by_cases r : returned
    · exact Or.inr (Or.inr ⟨r,by rw [twice];exact u.2⟩)
    · exact Or.inr (Or.inl ⟨p,r⟩)
  · exact Or.inl ⟨hit,p⟩

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.exactly_one
#print axioms BarrierRoundTrip.Thread.carries_iff
#print axioms BarrierRoundTrip.Thread.directed
#print axioms BarrierRoundTrip.Thread.one_fibre
#print axioms BarrierRoundTrip.Thread.first_loss
