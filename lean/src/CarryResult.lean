import CarryBypass

/-! Ordinary polynomial-time control with a true exchange, a forced
odd link for the repeated same lift, and an opposite lift on the
very same two certificates. The nonzero plane invariant and the
loss of that invariant in the full configuration are simultaneous.
The witnesses exchanged are not the single highest one. -/
namespace KnotRoundTrip.Next.Coherence.High
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15 cut spare)
open Spot.Ordered (code site sample after validAt)
open Spot.Ordered.Screen (axis block Z sheet)
open Chambers.Geo (Space draw)
open unitInterval
open scoped Classical
noncomputable section
open Spot.Ordered (Pair Data reply crown code finish ticket)
open Spot.Ordered.Screen (slide angular advance)
open BarrierRoundTrip.Positive.Lap (RunsOn)
variable {w : W}

def executes (w : W) (d : Bool) (f : I → Pair) :=
  let z := Z w
  Continuous f ∧ (∀ t, clear w (f t)) ∧ f 0=positions w false ∧
  (f 1).1=draw (Assignment.get (run (flip d) z (selected z false))) ∧
  (f 1).2=draw (Assignment.get (run (flip d) z (selected z true)))

theorem performs (h : 8≤w.length) (d : Bool) (l : B2.Diagram)
    (e : B2.swap (B2.exp l)) : executes w d (strand w false l) := by
  have t : finish false l=true := by
    rw [Spot.Ordered.swap,Bool.false_xor,decide_eq_true_eq];exact e
  refine ⟨strands _ _ _,valid h _ _,(ends _ _ _).1,?_,?_⟩
  · rw [(ends _ _ _).2,t,prescribed h d false];rfl
  rw [(ends _ _ _).2,t,prescribed h d true];rfl

theorem same_call (h : 8≤w.length) (d : Bool) :
    executes w d (strand w false [true]) ∧
    executes w d (strand w false [false]) ∧
    executes w d (strand w false [true,true,true]) ∧
    (∀ z : W, Function.Involutive (run (flip d) z)) ∧
    B2.links (B2.exp [true,true]) 1 ∧ B2.links (B2.exp [true,false]) 0 ∧
    ¬slide (clear w) (strand w false [true,true]) (strand w false [true,false]) ∧
    slide (active w) (strand w false [true,true]) (strand w false [true,false]) ∧
    ¬slide (clear w) (strand w false [true,true,true]) (strand w false [true]) ∧
    slide (active w) (strand w false [true,true,true]) (strand w false [true]) := by
  exact ⟨performs h _ _ (by unfold B2.swap;decide),performs h _ _ (by unfold B2.swap;decide),
    performs h _ _ (by unfold B2.swap;decide),twice d,rfl,rfl,mt (screen h).mp (by decide),
    (whole h).mpr (by decide),mt (screen h).mp (by decide),(whole h).mpr (by decide)⟩

theorem actual :
    RunsOn Spot.Ordered.family (reply crown) ∧ Spot.Ordered.center crown∈FP ∧
    ∃ g∈FP, ∃ c∈FP, ∀ w : W, 8≤w.length →
      let z := Z w
      (∃! b, Spot.Ordered.bad z b) ∧ Spot.Ordered.bad z 0 ∧
      (∀ d, Data g c z d ∧ iso d (flip d) ∧ permutes z (flip d) true ∧
        run (flip d) z ticket=ticket ∧ (∀ δ, fits d z δ ↔ 2≤δ)) ∧
      (∀ s l t, active w (strand w s l t)) ∧
      (∀ s l, advance (delta w ∘ strand w s l) (angular (B2.exp l))) ∧
      (∀ s l k, (slide (clear w) (strand w s l) (strand w s k) ↔ B2.exp l=B2.exp k) ∧
        (slide (active w) (strand w s l) (strand w s k) ↔ B2.exp l%2=B2.exp k%2)) ∧
      Spot.Ordered.tensors z (reply crown) (reply crown) := by
  obtain ⟨_,_,r,p,g,m,c,v,_,_,h⟩ := Spot.Ordered.single_board
  refine ⟨r,p,g,m,c,v,fun w n => ?_⟩
  have j := h w n
  exact ⟨j.2.2.2.1,(Spot.Ordered.classify _ _).mpr ⟨rfl,Spot.Free.yes w⟩,
    fun d => ⟨j.1 d,actual_iso d,prescribed n d,(on_set n d).2.2.2.1,minimum n d⟩,
    fun s l t => (valid n s l t).1,rotation n,fun _ _ _ => ⟨screen n,whole n⟩,
    (Spot.Ordered.two_controls w n).2.1⟩

end
end KnotRoundTrip.Next.Coherence.High
