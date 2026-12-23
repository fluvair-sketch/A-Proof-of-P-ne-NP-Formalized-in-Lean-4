import FlagCorners

/-! Exact equivalence with the induced cubical complex, including
all faces. Satisfying just a chosen rounding would be insufficient. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}

theorem to_real (u : Chambers.Geo.unit p) (h : ∀ a, corner p a → qualifies G z a) :
    allowed G z p := by
  have v := limits G z u
  have l : p (wire G z G.size)=0 := by
    have m := (h _ (corner_of p (fun _ => True))).1
    simpa [co] using m
  refine ⟨l,⟨v.1,?_⟩,v.2,?_⟩
  · intro i a j b r
    have m := (h _ (corner_of p (fun k => k≠site z 0))).2.2 i a j b r
    exact m.imp (fun s => Classical.byContradiction fun g => Bool.false_ne_true (s.symm.trans
       ((maximum p z a).mpr g))) (fun s => Classical.byContradiction fun g =>
         Bool.false_ne_true (s.symm.trans ((maximum p z b).mpr g)))
  intro i t
  obtain ⟨a,b,d⟩ := inspect p z t
  change slackAt G z p i=0 ∨ values G z p i=1 ∨ slackAt G z p (i+1)=1
  rw [seen l t.le,seen l t]
  rcases (h _ (corner_of p (probe G z i))).2.1 i t with m|m|m
  · exact .inl (not_not.mp (mt a.mpr (by rw [m];decide)))
  · exact .inr (.inl (b.mp m))
  exact .inr (.inr (d.mp m))

theorem to_bool (v : allowed G z p) (c : corner p a) : qualifies G z a := by
  refine ⟨(c _).1 v.1,?_,fun i t j r e =>
    (v.2.1.2 i t j r e).imp (maps c z t).1 (maps c z r).1⟩
  intro i l
  have m : slackAt G z p i=0 ∨ values G z p i=1 ∨ slackAt G z p (i+1)=1 :=
    v.2.2.2 i l
  rw [seen v.1 l.le,seen v.1 l] at m
  exact m.imp (c _).1 (fun u => u.imp (maps c z l).2 (c _).2)

def oldOK (d : Bool) (z : W) (p : Space) := ∀ a, corner p a →
    CNF.evalTotal a (Spot.Ordered.print d z)=true
def supported (G : Graph) (d : Bool) (z : W) (p : Space) :=
  ∀ i, width (formula G d z) ≤ i → p i=0

theorem space (G : Graph) (d : Bool) (z : W) (p : Space) :
    p∈cube (formula G d z) ↔ Chambers.Geo.unit p ∧ supported G d z p ∧
    oldOK d z p ∧ allowed G z p := by
  constructor
  · intro h
    have f (a : TotalAssignment) (c : corner p a) := (logic G d z a).mp (h.2 a c).2
    exact ⟨h.1,Chambers.Geo.finite_support h,fun a c => (f a c).1,
      to_real h.1 (fun a c => (f a c).2)⟩
  rintro ⟨t,s,k,h⟩
  exact ⟨t,fun a c => ⟨fun i p => (c _).1 (s _ p),
    (logic _ _ _ _).mpr ⟨k a c,to_bool h c⟩⟩⟩

def fiber (G : Graph) (d : Bool) (z : W) (y : Space) :=
  {p | p∈cube (formula G d z) ∧ proj z p=y}
def top (G : Graph) (d : Bool) (z : W) :=
  {p | p∈fiber G d z 0 ∧ p 2=1}
theorem top_read (h : p∈top G d z) : read G z p∈high G :=
  ⟨((space _ _ _ _).mp h.1.1).2.2.2.2,(zero_wire G z p).trans h.2⟩

end
end KnotRoundTrip.Next.Flags
