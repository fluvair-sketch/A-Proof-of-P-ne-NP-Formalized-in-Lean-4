import FillingFast

/-! The missing-cell problem is NP-complete even with one fixed
coordinate to forget, on an explicitly generated family admitting
the empty positive witness. The compared spaces are the very same
two calibration boards. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

open Spot (plain form toggle fiber flat)
open Calibration (warm cold)
variable {u : W}
def active (p : Space) := p 2≠0 ∧ p 2≠1

theorem forget_toggle (a : TotalAssignment) (b : Bool) :
    toggle true (put 0 b a)=put 0 (toggle true (put 0 b a) 0) a := by
  funext i
  by_cases e : i=0
  · subst i;rw [bit]
  rw [toggle,ite_eq_right (show i≠Spot.idx true from e),off _ _ e,off _ _ e]

theorem refill_eq (u : W) : refill (form true u) 0=projected (plain u) 0 := by
  ext p
  rw [real]
  change unit p ∧ p 0=1/2 ∧ each (form true u) 0 p ↔ _
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro e
    refine ⟨false,fun a h => ?_⟩
    obtain ⟨b,v⟩ := e _ h
    have k := (Spot.swap_vertices _ _ _).mpr v
    have l : toggle true (put 0 b a) 0=false := Offset.blank k true
    rw [forget_toggle,l] at k
    exact k
  rintro ⟨b,v⟩ a h
  have l := (v _ h)
  have m : Chambers.vertex (form true u) (toggle true (put 0 b a)) :=
    (Spot.swap_vertices _ _ _).mp (by rw [Spot.invert];exact l)
  rw [forget_toggle] at m
  exact ⟨_,m⟩

theorem same_shadow (p : Space) (t : ℝ) : erase 0 (Offset.shear true t p)=erase 0 p := by
  funext i
  by_cases e : i=0
  · subst i;rw [erase,here,erase,here]
  rw [erase,there e,Offset.shear,ite_eq_right (show i≠Spot.idx true from e),erase,there e]

theorem clipping (u : W) :
    projected (form true u) 0={p∈projected (plain u) 0 | p 2=0 ∨ p 2=1} := by
  ext p
  constructor
  · rintro ⟨x,h,rfl⟩
    have t := Offset.lower (show x∈fiber true u (Spot.proj u x) from ⟨h,rfl⟩)
    refine ⟨⟨_,t.1,same_shadow _ _⟩,?_⟩
    rw [erase,there (by decide : 2≠0)];exact Spot.discrete h
  rintro ⟨⟨x,h,rfl⟩,t⟩
  rw [erase,there (by decide : 2≠0)] at t
  have k := Offset.upper true (show x∈flat u (Spot.proj u x) from ⟨h,rfl⟩) t
  exact ⟨_,k.1,same_shadow _ _⟩

theorem missing_iff (u : W) (p : Space) :
    absent (form true u) 0 p ↔ p∈projected (plain u) 0 ∧ active p := by
  rw [absent,refill_eq,clipping,Set.mem_ofPred_eq,active]
  tauto

theorem high (h : Spot.on u) :
    ∃ a b, thin 0 2 2 a b ∧ oppositeAt (form true u) 0 a b ∧ a 2=false ∧ b 2=true := by
  obtain ⟨b,v,r⟩ := (Spot.entire true u).mpr h
  have g : Spot.stage true u Chambers.zero b := ⟨v,(Spot.lit v r).1⟩
  obtain ⟨w,t,_⟩ := Spot.drop g
  let a := Spot.depress true b
  have s : a 0=false := (Offset.twin_bit w.1).trans t
  have e : b 0=true := (Offset.twin_bit v).trans r
  have l : thin 0 2 2 a b := fun i z c _ => (Spot.change_bound true b _ c z).symm
  refine ⟨a,b,l,⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,t,r⟩
  · rw [available,same s];exact w.1
  · intro y
    have p : put 0 true a 0=put 0 true a 2 := Offset.twin_bit y
    rw [bit,off _ _ (by decide : 2≠0),show a 2=false from t] at p;contradiction
  · rw [available,same e];exact v
  · intro y
    have p : put 0 false b 0=put 0 false b 2 := Offset.twin_bit y
    rw [bit,off _ _ (by decide : 2≠0),r] at p;contradiction
  intro c m
  rcases m 2 (by decide) with f|f
  · refine ⟨false,(agree (a:=c) (b:=a) ?_ _ _).mpr ?_⟩
    · intro i j
      by_cases d : i=2
      · rwa [d]
      exact (m i j).elim id (fun e => e.trans (l i j d d).symm)
    rw [available,same s];exact w.1
  refine ⟨true,(agree (a:=c) (b:=b) ?_ _ _).mpr ?_⟩
  · intro i j
    by_cases d : i=2
    · rwa [d]
    exact (m i j).elim (fun e => e.trans (l i j d d)) id
  rw [available,same e];exact v

theorem gate (u : W) : differs (form true u) 0 ↔ Spot.on u := by
  constructor
  · rintro ⟨p,t⟩
    obtain ⟨a,b,f,g,c⟩ := inside t
    have v := c.2.1.1
    have h : put 0 true b 2=true := (Offset.twin_bit v).symm.trans (bit _ _ _)
    exact (Spot.lit v h).2
  intro h
  obtain ⟨a,b,_,v,_⟩ := high h
  exact ⟨_,missing v⟩

theorem encoded (φ : CNF) (h : φ.Is3CNF) : φ.encode∈language ↔ differs φ 0 := by
  constructor
  · rintro ⟨ψ,p,_,t⟩
    exact (CNF.encode_injective p).symm ▸ t
  exact fun t => ⟨_,rfl,h,t⟩
theorem critical (u : W) : cold u∈language ↔ Spot.on u :=
  (encoded _ (Spot.shape true u)).trans (gate u)
theorem complete : NPComplete language := by
  have p := mem_FP_comp NameSwap.panel_fp (Spot.fast true)
  exact ⟨in_np,SAT.NPHard_language.of_reduction
    ⟨fun w => cold (NameSwap.panel w),p,fun w =>
      ((critical _).trans (Spot.panel_on w)).symm⟩⟩
end
end KnotRoundTrip.Next.Filling
