import RingLevel

/-!
The orientation set is induced by actual successful continuations
on the nominated 3-CNF.  It is semantic notation, never a field
handed to the middle program.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

def seen (y a : W) (b : Bool) := ∃ w, path y a w ∧ phase w=b
def support (y a : W) : Middle.State := (decide (seen y a false),decide (seen y a true))
def twoSides (y a : W) := ∀ b, seen y a b
def ports (y a : W) := Middle.opened (support y a)

theorem bit (y a : W) (b : Bool) : Middle.allow (support y a) b=true ↔ seen y a b := by
  cases b <;> simp [Middle.allow,support]

theorem twice_at (y a : W) : twoSides y a ↔ support y a=Middle.both := by
  constructor
  · exact fun h => Prod.ext ((bit _ _ false).mpr (h false)) ((bit _ _ true).mpr (h true))
  · intro e b
    rw [← bit,e];cases b <;> rfl

variable {y a : W}
theorem base_seen (s : Static.valid y a) : seen y a false :=
  ⟨_, first s,init_phase _⟩

theorem at_address (s : Static.valid y a) :
    (completeAt y a ↔ ¬twoSides y a) ∧
    (completeAt y a ↔ support y a = Middle.one false) ∧
    (completeAt y a ↔ ∃ b, seen y a b ∧ ∀ z∈ports y a, z≠Middle.lost b) := by
  have exact : completeAt y a ↔ ¬twoSides y a := by
    rw [(cuts s).2.2.2]
    constructor
    · intro all side
      obtain ⟨w,p,r⟩ := side true
      exact Bool.false_ne_true ((all _ p).symm.trans r)
    · intro no w v
      cases e : phase w
      · rfl
      · apply False.elim
        apply no
        intro b
        cases b
        · exact base_seen s
        · exact ⟨_,v,e⟩
  have unique : completeAt y a ↔ support y a = Middle.one false := by
    have f := base_seen s
    have t : twoSides y a ↔ seen y a true := by
      constructor
      · exact fun h => h true
      · intro h b;cases b
        · exact f
        · exact h
    rw [exact,t]
    simp [support,f,Middle.one]
  refine ⟨exact,unique,?_⟩
  constructor
  · intro c
    refine ⟨false,base_seen s,fun z p => ?_⟩
    have e := (Finset.mem_filter.mp p).2
    rw [unique.mp c,Middle.single] at e
    exact e
  · rintro ⟨b,_,h⟩
    apply exact.mpr
    intro both
    apply h (Middle.lost b) _ rfl
    rw [ports,(twice_at _ _).mp both]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Middle.free _⟩

theorem on_linked (l : Shores.linked y) (p : Stars.vertex y a) :
    (twoSides y a ↔ Stars.live y a) ∧
    (completeAt y a ↔ Shores.hole y a) ∧
    (completeAt y a ↔ Static.value (Static.base y) a=1) := by
  obtain ⟨s,_,routes,read⟩ := l a p
  have hit : twoSides y a ↔ Stars.live y a := by
    constructor
    · intro h
      obtain ⟨w,⟨i,j,t⟩,e⟩ := h true
      obtain ⟨r,rfl⟩ := SecondExchange.e.surjective i
      obtain ⟨c,rfl⟩ := SecondExchange.e.surjective j
      rcases (routes.1 r c).mp ⟨w,t⟩ with diag|off
      · subst c
        exact (Bool.false_ne_true (((position s _ _ t).mpr rfl).symm.trans e)).elim
      · exact off.2
    · intro yes b
      cases b with
      | false => exact base_seen s
      | true =>
        let i := Weave.OddCube.origin
        obtain ⟨w,hw⟩ := (routes.1 i (Cut.mate i)).mpr (Or.inr ⟨rfl,yes⟩)
        refine ⟨w,⟨_,_,hw⟩,?_⟩
        cases e : phase w
        · exact (Cut.mate_free i (SecondExchange.e.injective ((position s _ _ hw).mp e))).elim
        · rfl
  have h := (at_address s).1.trans (not_congr hit)
  exact ⟨hit,h.trans (and_iff_right p).symm,h.trans read.symm⟩

theorem sole {x h : W} (yok : Thread.Built x y) (hole : Shores.hole y h)
    (a : W) (v : Stars.vertex y a) :
    (completeAt y a ↔ a=h) ∧ (twoSides y a ↔ a≠h) := by
  have p := (on_linked yok.1 v).2.1.trans (Thread.singleton yok hole a)
  have q := ((at_address (yok.1 a v).1).1.symm.trans p)
  exact ⟨p,not_not.symm.trans (not_congr q)⟩

theorem price_of_stability (s : Static.valid y a) :
    (completeAt y a ↔ (ports y a).card=3) ∧ (twoSides y a ↔ (ports y a).card=4) := by
  by_cases same : completeAt y a
  · have eq := (at_address s).2.1.mp same
    have ne := (at_address s).1.mp same
    have h : (ports y a).card=3 := by
      rw [ports,eq,(Middle.parity _).2]
      exact ⟨false,rfl,fun b h => by cases b <;> first | rfl | contradiction⟩
    rw [h];simp [same,ne]
  · have e : twoSides y a := not_not.mp (mt (at_address s).1.mpr same)
    have h : (ports y a).card=4 := by rw [ports,(twice_at _ _).mp e];exact Middle.erased.1
    rw [h];simp [same,e]

end
end Elevator.Circuit
#print axioms Elevator.Circuit.at_address
#print axioms Elevator.Circuit.on_linked
#print axioms Elevator.Circuit.sole
#print axioms Elevator.Circuit.price_of_stability
