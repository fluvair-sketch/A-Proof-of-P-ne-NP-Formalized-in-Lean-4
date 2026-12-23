import TurnIntervals

/-! One explicit winding construction. It uses the raw positive
ticket identifiers, not the separate list of ten measured addresses.
No all-candidates loop enumeration is demanded of a solver. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Coherence.High (strand clear active delta)
open Spot.Ordered.Screen (advance adv_unique angular slide)
open SlotSpace (beta returnMap)
open Positive.Lap (precision)

def live (x a : W) := decide (Thread.candidate x a ∧ Shores.side a=true)
def index (x : W) := ways (span x) (live x)
def diagram (x : W) := weave (span x) (live x)
def motion (w x : W) := circuit w (span x) (live x)
def read (x a : W) := row (live x a)

theorem exact_id (x a : W) : live x a=true ↔ a∈Positive.Lap.losses Positive.self x := by
  rw [live,decide_eq_true_eq,Tickets.positive]
  constructor
  · rintro ⟨c,h⟩
    have u : a≠Shores.repeated x false := by intro k;rw [k,Shores.repeated_side] at h;contradiction
    exact ⟨c.1,c.2.resolve_left u⟩
  rintro ⟨l,h,t⟩;exact ⟨⟨l,.inr ⟨h,t⟩⟩,h⟩

theorem value (x : W) : index x=Tickets.rank x := by
  have e : (widthSet (span x)).filter (fun a => live x a=true)=Positive.Lap.losses Positive.self x := by
    ext a
    rw [mem_filter,Expo.mem,exact_id]
    exact and_iff_right_of_imp fun q => ((Tickets.positive x a).mp q).1
  rw [index,ways,e,Tickets.rank]

theorem cheap {X A : W → W} (t : X∈FP) (u : A∈FP) :
    (fun z => read (X z) (A z))∈FP := by
  have h := (Thread.candidate_fp t u).and (Shores.side_fp u)
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true]) h.flag_mem_FP

theorem direct (d : Bool) :
    (fun z => read (code d (pairFst z)) (pairSnd z))∈FP :=
  cheap (mem_FP_comp pairFst_mem_FP (Spot.Ordered.quick d)) pairSnd_mem_FP

theorem whole_turns (h : 8≤w.length) (x : W) :
    (∀ t, clear w (motion w x t)) ∧
    (∀ a : W, a.length=span x → ∀ t, motion w x (locate a t)=strand w false (read x a) t) ∧
    advance (delta w ∘ motion w x) (angular (2*(Tickets.rank x:ℤ))) ∧
    B2.links (B2.exp (diagram x)) (Tickets.rank x) ∧
    (slide (active w) (strand w false (diagram x)) (strand w false [])) := by
  have j : B2.exp (diagram x)=2*(Tickets.rank x:ℤ) := by
    rw [←value];exact (populations _ _).2
  refine ⟨every h _ _,fun a v t => ?_,?_,j,(Coherence.High.whole h).mpr ?_⟩
  · rw [motion,←v,local_value];rfl
  · rw [←j];exact increment h _ _
  rw [j,B2.exp];omega

theorem genuine {y : W} (h : 8≤w.length) (c : Positive.compiled x y) :
    B2.links (B2.exp (diagram x)) (beta (returnMap x y)) ∧
    Tickets.second x Positive.self=precision x*index x ∧
    (∀ k, advance (delta w ∘ motion w x) (angular (2*k)) → k=Tickets.rank x) ∧
    (∀ d, slide (clear w) (motion w x) (strand w false d) →
       2*Tickets.rank x≤d.length) := by
  obtain ⟨_,_,v,j,_⟩ := whole_turns h x
  rw [Tickets.exact c,value,Tickets.bill]
  refine ⟨j,rfl,fun k u => ?_,fun d u => ?_⟩
  · have e := Spot.Ordered.Screen.angular_inj (adv_unique u v)
    omega
  rw [←value];exact (project h d u).2

end
end KnotRoundTrip.Next.Turns
