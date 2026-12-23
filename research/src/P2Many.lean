import P2Price
import XUniversal

/-! Unlike the permanently missing observation, the number of other
positive tickets is flexible. It can be the size of any polynomially
bounded, polynomial-time verifiable certificate set on the carrier. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity BarrierRoundTrip
open Thread (Built Public candidate marks)
open Plain (sound price)
open Register (Gate)
open Stars (W)
open Finset
open scoped Classical
noncomputable section
variable {g : W → W} {S : W → Finset W} {p : Polynomial ℕ}

theorem list (scale : Carrier.sized S p) (z : W) :
    firstSet (Carrier.machine S p) (Carrier.instanceOf p z)=
      insert (Carrier.crown (Carrier.instanceOf p z))
        ((S z).image (Carrier.addr (Carrier.instanceOf p z) z)) := by
  let x := Carrier.instanceOf p z
  rw [←Carrier.marked scale z]
  ext a
  rw [first_mem]
  constructor
  · exact fun t => mem_filter.mpr ⟨Thread.allowed.mpr t.2.1,t.1⟩
  intro m
  refine ⟨(mem_filter.mp m).2,?_⟩
  have e := (Carrier.agree scale z).1
  rw [←e] at m
  exact (mem_filter.mp m).2.2.1.1

theorem filled (b : ∀ x, Built x (g x)) (scale : Carrier.sized S p) (z : W) :
    let x := Carrier.instanceOf p z
    let D := Carrier.machine S p
    firstSet D x=insert (Carrier.crown x) ((S z).image (Carrier.addr x z)) ∧
    lastSet D x=(S z).image (Carrier.addr x z) ∧
    (firstSet D x).card=(S z).card+1 ∧ (lastSet D x).card=(S z).card ∧
    price x (g x) (norm D x)=1+2*(S z).card := by
  let x := Carrier.instanceOf p z
  let D := Carrier.machine S p
  have s := Carrier.safe_machine S p (b x)
  have m : Thread.best x (Carrier.crown x) := Carrier.highest _
  have entered := list scale z
  have line := split (b x) s m
  have ne : Carrier.crown x∉(S z).image (Carrier.addr x z) := by
    rintro h
    obtain ⟨w,_,e⟩ := mem_image.mp h
    exact Carrier.different _ _ _ e
  have last : lastSet D x=(S z).image (Carrier.addr x z) := by
    have eq : insert (Carrier.crown x) (lastSet D x)=insert (Carrier.crown x)
        ((S z).image (Carrier.addr x z)) := line.1.symm.trans entered
    have miss : Carrier.crown x∉lastSet D x := line.2
    exact (erase_insert miss).symm.trans
      ((congrArg (fun a : Finset W => a.erase (Carrier.crown x)) eq).trans (erase_insert ne))
  have l : (lastSet D x).card=(S z).card := by
    rw [last,card_image_of_injective _ (Carrier.separate x z)]
  have a := original (b x) s
  exact ⟨entered,last,a.1.trans (congrArg (·+1) l),l,a.2.2.1.trans (by rw [l])⟩

def nine : Finset W := (range 9).image fun m => List.replicate m false
theorem number : nine.card=9 := by
  have inj : Function.Injective (fun m : ℕ => List.replicate m false) := by
    intro i j e
    simpa only [List.length_replicate] using congrArg List.length e
  rw [nine,card_image_of_injective _ inj,card_range]

theorem bounded : Carrier.sized (fun _ => nine) (Polynomial.C 8) := by
  intro z w h
  obtain ⟨i,f,rfl⟩ := mem_image.mp h
  rw [List.length_replicate,Polynomial.eval_C]
  exact Nat.le_of_lt_succ (mem_range.mp f)

theorem finite_query (T : Finset W) : FPPred (fun z => pairSnd z∈T) := by
  induction T using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert a _ _ ih =>
    exact ((Board.eq_fp pairSnd_mem_FP (constFn_mem_FP a)).or ih).of_iff fun _ => by simp

def nineGate := Carrier.machine (fun _ => nine) (Polynomial.C 8)
def sample := Carrier.instanceOf (Polynomial.C 8)
theorem public_nine : Public nineGate :=
  Carrier.public_machine (show Ambiguity.Counter (fun _ => nine) from
    ⟨finite_query _,_,bounded⟩) _
theorem sample_fp : sample∈FP := Carrier.instance_fp _
theorem sample_injective : Function.Injective sample := Carrier.same _
theorem safe_nine {x y : W} (h : Built x y) : sound x y (nineGate x) :=
  Carrier.safe_machine _ _ h

theorem ten (b : ∀ x, Built x (g x)) (z : W) :
    let x := sample z
    (firstSet nineGate x).card=10 ∧ (lastSet nineGate x).card=9 ∧
    price x (g x) (norm nineGate x)=19 ∧ price x (g x) (nineGate x)=19 ∧
    price x (g x) (Carrier.base x)=1 := by
  obtain ⟨_,_,m,l,t⟩ := filled b bounded z
  obtain ⟨_,a,p,_⟩ := Carrier.amount b bounded z Weave.OddCube.origin
  rw [number] at m l t p
  exact ⟨m,l,t,p,a⟩

end
end KnotRoundTrip.Next.Reverse
