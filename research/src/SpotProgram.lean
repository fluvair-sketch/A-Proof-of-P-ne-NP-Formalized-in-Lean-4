import SpotCost

/-! A uniform P solver may read the entire middle board. Under
collapse a single FP program can even output the optimum whose third
bit reveals whether the exceptional chamber exists. Its output is
a legal binary word. No ambient continuity of the computation follows. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Shores (span payload)
open Thread (candidate best)
open scoped Classical
noncomputable section

theorem guard_first (z : W) : Guard.first (emit true z) ↔ on z := by
  rw [emit,NameSwap.first_total (shape _ _),←entire true z]
  constructor
  · rintro ⟨a,h,b⟩
    have e : a 0=a 2 := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp h).1).1.2
    exact ⟨_,Chambers.full h,(ite_eq_left (large true z)).trans (e.symm.trans b)⟩
  rintro ⟨a,h,b⟩
  have e : a 0=a 2 := ((NameSwap.evaluated _ _ _ _).mp ((semantics _ _ _).mp h.2).1).1.2
  exact ⟨a,h.2,e.trans b⟩

theorem low_address {x a : W} (p : candidate x a) (h : Assignment.get (payload a) 0=false) :
    a≤Guard.start x := by
  obtain ⟨l,e|⟨s,_⟩⟩ := p
  · rw [e]
    exact (Thread.preferred (Shores.repeated_side _ _) (show Shores.side (Guard.start x)=true from rfl)
      (by rw [Shores.repeated,List.length_replicate,span];omega)).le
  cases a with
  | nil => simp [span] at l
  | cons b a =>
    change b=true at s;subst b
    apply Shape.prepend_le
    apply Peak.upper 0 (span x-3) a _ h
    rw [List.length_cons] at l
    unfold span at *;omega

theorem flag {z a : W} (p : best (emit true z) a) :
    (Shores.side a=true ∧ Assignment.get (payload a) 2=true) ↔ on z := by
  by_cases yes : asks z
  · have ok := (answer true z).mpr yes
    have w : ThreeSAT.Witness (emit true z) (payload a) := (Thread.answer p).2.mpr ok
    have v := ((Inside.Channel.truth (shape true z) _).mp w).2
    have tick : Assignment.get (payload a) 0=Assignment.get (payload a) 2 :=
      ((NameSwap.evaluated _ _ _ _).mp
        ((semantics true z (Assignment.get (payload a))).mp v).1).1.2
    rw [and_iff_right ((Thread.answer p).1.mpr ok),←tick,←guard_first]
    refine ⟨fun h => ⟨_,w,h⟩,?_⟩
    rintro ⟨u,t,h⟩
    by_contra e
    exact not_lt_of_ge ((p.2 _ (Shape.accepted t)).trans
      (low_address p.1 (Bool.eq_false_iff.mpr e))) (Guard.higher t h)
  exact iff_of_false (fun h => yes ((answer _ _).mp ((Thread.answer p).1.mp h.1)))
    (fun u => yes ((NameSwap.yes z).mpr ⟨_,u.2.2⟩))

def precise := ∃ f∈FP, ∀ z, best (emit true z) (f z)
theorem precise_iff : precise ↔ P=NP := by
  constructor
  · rintro ⟨f,p,h⟩
    apply ((criterion true).2).mp
    apply FPPred.mem_P
    exact ((Shores.side_fp p).and (FPPred.getBit (mem_FP_comp p Shape.payload_fp) (UnaryFn.const 2))).of_iff fun z =>
      (flag (h z)).trans (unique _ _).symm
  intro e
  obtain ⟨f,p,h⟩ := BarrierRoundTrip.Boundary.selector_iff.mpr e
  exact ⟨_,mem_FP_comp (fast true) p,fun z => (BarrierRoundTrip.Boundary.one_word _ _).mp (h _)⟩

end
end KnotRoundTrip.Next.Spot
