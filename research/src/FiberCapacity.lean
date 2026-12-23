import FiberAttach

/-! Cut at the live fibres on the side opposite the vacancy.
The two sides now have different capacities. The argument allows
any change of payload and arbitrary, possibly lossy, compressions. -/
namespace BarrierRoundTrip.Thread.Crossing
open Complexity
open Stars (W live vertex)
open Shores (side span)
open scoped Classical
noncomputable section

def fromSide (x h : W) := (ports x).filter fun a => side a ≠ side h
def toSide (x h : W) := (ports x).filter fun a => side a = side h
def freeSlots (x h : W) := (toSide x h).erase h

theorem through {x a : W} (ha : a ∈ ports x) :
    flip a ∈ ports x ∧ side (flip a) = !side a :=
  ⟨allowed.mpr ((len_flip a).trans (allowed.mp ha)),
    side_flip (by rw [allowed.mp ha,span];omega)⟩

theorem capacity {x h : W} (p : h ∈ ports x) :
    (fromSide x h).card = (freeSlots x h).card + 1 := by
  have e : (fromSide x h).image flip = toSide x h := by
    ext a
    constructor
    · intro mem
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨q,other⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨(through q).1,(through q).2.trans
        ((by decide : ∀ b c : Bool, b ≠ c → (!b) = c) _ _ other)⟩
    · intro mem
      obtain ⟨q,s⟩ := Finset.mem_filter.mp mem
      refine Finset.mem_image.mpr ⟨flip a,Finset.mem_filter.mpr ⟨(through q).1,?_⟩,twice a⟩
      rw [(through q).2,s];cases side h <;> decide
  have inj : Function.Injective flip := Function.LeftInverse.injective twice
  rw [← Finset.card_image_of_injective _ inj,e,freeSlots]
  exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨p,rfl⟩ :
    h ∈ toSide x h)).symm

theorem source_live {x y h a : W} (b : Built x y) (u : Shores.hole y h)
    (p : a ∈ fromSide x h) : live y a := by
  obtain ⟨q,ne⟩ := Finset.mem_filter.mp p
  have val := (b.2.1 a).mpr (allowed.mp q)
  exact Classical.byContradiction fun no =>
    ne (congrArg side ((unique b).unique ⟨val,no⟩ u))

theorem destination {x y h a : W} (b : Built x y) (u : Shores.hole y h) :
    a ∈ freeSlots x h ↔ side a=side h ∧ live y a := by
  rw [freeSlots,Finset.mem_erase,toSide,Finset.mem_filter]
  constructor
  · rintro ⟨ne,p,eq⟩
    exact ⟨eq,Classical.byContradiction fun no =>
      ne ((unique b).unique ⟨(b.2.1 a).mpr (allowed.mp p),no⟩ u)⟩
  · rintro ⟨eq,yes⟩
    exact ⟨fun same => u.2 (same ▸ yes),allowed.mpr ((b.2.1 _).mp (valid_live yes)),eq⟩

def across (x h : W) (R : W → W) := (fromSide x h).filter fun a => side (R a)=side h
def missed (x h : W) (R : W → W) := (fromSide x h).filter fun a => side (R a)≠side h
def lost (x h : W) (R : W → W) := (across x h R).filter fun a => R a=h
def good (x h : W) (R : W → W) := (across x h R).filter fun a => R a≠h
def reached (x h : W) (R : W → W) := (good x h R).image R
def merged (x h : W) (R : W → W) := (good x h R).card - (reached x h R).card
def idle (x h : W) (R : W → W) := (freeSlots x h).card - (reached x h R).card

theorem valid_range {x y h : W} (b : Built x y) (R : W → W) (l : legal y R) :
    reached x h R ⊆ freeSlots x h := by
  intro a mem
  obtain ⟨t,r,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨p,ne⟩ := Finset.mem_filter.mp r
  obtain ⟨q,s⟩ := Finset.mem_filter.mp p
  have vt := (b.2.1 _).mpr (allowed.mp (Finset.mem_filter.mp q).1)
  exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr
    ⟨allowed.mpr ((b.2.1 _).mp ((l _).mpr vt)),s⟩⟩

/-- Excess multiplicity counts an arrival of multiplicity d by d-1.
No injectivity, involution, or conservation of the tail is assumed. -/
theorem balance {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (R : W → W) (l : legal y R) :
    (missed x h R).card + (lost x h R).card + merged x h R = 1 + idle x h R := by
  have a : (across x h R).card + (missed x h R).card = (fromSide x h).card :=
    Finset.card_filter_add_card_filter_not (s:=fromSide x h) (fun t => side (R t)=side h)
  have c : (lost x h R).card + (good x h R).card = (across x h R).card :=
    Finset.card_filter_add_card_filter_not (s:=across x h R) (fun t => R t=h)
  have p := capacity (allowed.mpr ((b.2.1 _).mp u.1))
  have i : (reached x h R).card ≤ (good x h R).card := Finset.card_image_le
  have j := Finset.card_le_card (valid_range (h:=h) b R l)
  unfold merged idle
  omega

/-- If one insists that every live source on the larger side changes
side, its only two exits are loss of a fibre or merger of two fibres. -/
theorem dichotomy {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (R : W → W) (turn : ∀ a ∈ fromSide x h, side (R a)=side h) :
    (∃ a ∈ fromSide x h, escapes y R a) ∨
      ∃ a ∈ fromSide x h, ∃ c ∈ fromSide x h, a ≠ c ∧ R a=R c ∧ live y (R a) := by
  by_cases bad : ∃ a ∈ fromSide x h, escapes y R a
  · exact Or.inl bad
  have pass (a : W) (p : a ∈ fromSide x h) : live y (R a) :=
    Classical.byContradiction fun no => bad ⟨a,p,source_live b u p,no⟩
  have sub : (fromSide x h).image R ⊆ freeSlots x h := by
    intro t ht
    obtain ⟨a,p,rfl⟩ := Finset.mem_image.mp ht
    exact (destination b u).mpr ⟨turn a p,pass a p⟩
  right
  by_contra! no
  have inj : Set.InjOn R ↑(fromSide x h) := by
    intro a ha c hc eq
    exact Classical.byContradiction fun ne => no a ha c hc ne eq (pass a ha)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,capacity (allowed.mpr ((b.2.1 _).mp u.1))] at count
  omega

end
end BarrierRoundTrip.Thread.Crossing
#print axioms BarrierRoundTrip.Thread.Crossing.capacity
#print axioms BarrierRoundTrip.Thread.Crossing.balance
#print axioms BarrierRoundTrip.Thread.Crossing.dichotomy
