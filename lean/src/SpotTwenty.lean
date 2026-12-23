import SpotTen
import SpotOutcome

/-! The complete slot sets, the actual maximum and the numerical
accounts in both presentations. This is an independent unbounded
realization of the old 20/19 and 20/20 controls. -/
namespace KnotRoundTrip.Next.Spot.Ten
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle
open Thread (best candidate Built Public)
open Register (Gate)
open NameSwap (panel)
open Positive.Lap (RunsOn)
open Chambers.Geo (Space cube)
open scoped Classical
noncomputable section
variable {w x y u : W}

def material (z x y : W) (d s : Bool) := Reverse.slots (common z) x y d s
def expected (z : W) (d s : Bool) :=
  if d && s then (listed z).erase (idAt z 0,true) else listed z

theorem complete {g c : W → W} (p : pairOf (panel w) x)
    (b : Built x (g x)) (t : Positive.compiled x (c x)) :
    let z := panel w
    Plain.sound x (g x) (table z) ∧ Plain.price x (g x) (table z)=19 ∧
    Reverse.Counts (common z) x (c x) 19 ∧
    (∀ d s, material z x (c x) d s=expected z d s) ∧
    (∀ a, Reverse.missing (common z) x a ↔ a=idAt z 0) ∧
    (∀ j, Reverse.backward JointLink.x0 (JointLink.Artin.lock JointLink.x0 JointLink.y0 j)
      (common z) x≠1) := by
  let z := panel w
  let D := common z
  have ok : Plain.sound x (g x) (D x) := safe p b
  have top := (fits p).1
  have n : (Reverse.firstSet D x).card=10 := by rw [show D=common (panel w) from rfl,
    addresses p,number]
  have norm : Reverse.norm D x=table z := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [Reverse.normalized,←Reverse.first_mem]
    change _ ↔ decide (a∈names z)=true
    rw [decide_eq_true_iff,show Reverse.firstSet D x=names z from addresses p]
  obtain ⟨l,_,r,_⟩ := Reverse.original b ok
  have price : Plain.price x (g x) (Reverse.norm D x)=19 := by omega
  have chart (d s : Bool) (q : (d && s)=false) :
      Reverse.slots D x (c x) d s=listed z := by
    rw [Reverse.ordinary t D d s q,show Reverse.firstSet D x=names z from addresses p];rfl
  refine ⟨ok,norm ▸ price,Reverse.count_at t b ok price,?_,?_,?_⟩
  · intro d s
    change Reverse.slots D x (c x) d s=expected z d s
    by_cases e : (d && s)=false
    · rw [expected,e];exact chart d s e
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false e)
    have h := Reverse.lose_one t b ok top
    change _ = (listed z).erase (idAt z 0,true)
    rw [←chart true false rfl,h.1,Finset.erase_insert h.2.1]
  · intro a
    exact (Reverse.obligatory b ok).trans
      ⟨fun e => (Thread.max_unique _).unique e top,fun e => e.symm ▸ top⟩
  intro j
  exact (Reverse.detect b ok j).1.mpr
    ((Reverse.amounts b ok).2.2.1.mp (by rw [price];decide))

def domain (x : W) := ∃ w, pairOf (panel w) x
theorem all : ∃ f, RunsOn domain f := by
  apply Positive.Lap.from_maxima Guard.start_fp
  rintro x ⟨w,p⟩
  obtain ⟨h,u⟩ := good p
  exact ⟨Shape.accepted h,fun _ v => Guard.lower u v⟩

theorem contrast :
    Public table ∧
    ∃ g∈FP, ∃ c∈FP, ∃ f, RunsOn domain f ∧
    (∀ x, Built x (g x)) ∧ (∀ x, Positive.compiled x (c x)) ∧
    ∀ w, let z := panel w
         let x := emit false z
         let y := text z
         (∀ d s, material z x (c x) d s=material z y (c y) d s) ∧
         (∀ t, pairOf z t → best t (idAt z 0) ∧ observedAt f t (idAt z 0) ∧
           Reverse.Counts (common z) t (c t) 19 ∧ Plain.price t (g t) (table z)=19) ∧
         charges f x=charges f y ∧
         (∀ p : Space, p∈cube (expand z) → IsPathConnected (flat z p)) ∧
         ((∃! p, exceptional false z p) ↔ w∈SAT.language) := by
  obtain ⟨g,u,b⟩ := Thread.build
  obtain ⟨c,v,t⟩ := Positive.build
  obtain ⟨f,m⟩ := all
  refine ⟨quick,g,u,c,v,f,m,b,t,fun w => ?_⟩
  let z := panel w
  have l : pairOf z (emit false z) := .inl rfl
  have r : pairOf z (text z) := .inr rfl
  have both {a} (p : pairOf z a) := complete p (b _) (t _)
  refine ⟨fun d s => ((both l).2.2.2.1 d s).trans ((both r).2.2.2.1 d s).symm,
    fun a p => ⟨(fits p).1,report m ⟨w,p⟩ (fits p).1,(both p).2.2.1,(both p).2.1⟩,
    ?_,fun _ h => trivial h,active _ _⟩
  change charges f (emit false z)=charges f (text z)
  rw [(paid m (show domain (emit false z) from ⟨w,l⟩)).1,(paid m (show domain (text z) from ⟨w,r⟩)).1]
  simp only [Positive.Lap.fullPrice,Positive.Lap.precision,aligned false z]

end
end KnotRoundTrip.Next.Spot.Ten
