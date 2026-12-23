import SlotMask

/-! The same arithmetic mask as Positive.Lap, not a new formal bill.
Without a positive response, one whole charge q moves per return
cycle of the all-candidates gate, and is exactly repaid. With a
positive response, none moves. The exceptional channel is present
in either case. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Thread (best Built)
open Shores (span SAT3)
open Reverse (slots)
open BarrierRoundTrip.Positive.Lap
variable {x y h z : W} {f : W → W}

def returnMap (x y : W) := slots fullGate x y true true
def weight (f : W → W) (x y : W) := if x∈solved f then 0 else beta (returnMap x y)
def codeAt (x h a : W) := ticket x (exchange x h a)

theorem positions (c : Positive.compiled x y) (q : best x h) (n : x∉solved f) :
    (mask f x).image word = (double (returnMap x y)).image (codeAt x h) := by
  rw [returnMap,kept c]
  have r : (mask f x).image word=(losses f x).image (ticket x) := by
    ext u
    constructor
    · intro e
      obtain ⟨i,g,rfl⟩ := mem_image.mp e
      obtain ⟨k,m⟩ := (in_mask f x i).mp g
      exact mem_image.mpr ⟨_,(in_losses _ _ _).mpr m,k.symm⟩
    intro e
    obtain ⟨a,t,rfl⟩ := mem_image.mp e
    have v := (in_losses _ _ _).mp t
    obtain ⟨j,l⟩ := Positive.Lap.recover v.1.2.1.1
    obtain ⟨i,b⟩ := onto j
    refine mem_image.mpr ⟨i,(in_mask f x i).mpr ?_,b⟩
    rw [chosen,b,l];exact ⟨rfl,v⟩
  rw [r,←moved q n,Finset.image_image];rfl

theorem rows_distinct (c : Positive.compiled x y) (q : best x h) :
    Set.InjOn (codeAt x h) (↑(double (returnMap x y))) := by
  have u {a : W} (p : a∈double (returnMap x y)) :
      mid x (codeAt x h a)=exchange x h a := by
    rw [returnMap,kept c] at p
    have e := (exchange_ok q a).mpr ((all_returned q a).mp p).1
    exact (Positive.Lap.recover e.1).2
  intro a p b t v
  apply (exchange _ _).injective
  rw [←u p,←u t,v]

theorem mass (c : Positive.compiled x y) (f : W → W) :
    (losses f x).card=weight f x y ∧ (mask f x).card=weight f x y := by
  rw [counts,weight,active_count,returnMap,betti,kept c]
  exact ⟨rfl,rfl⟩

theorem bills (c : Positive.compiled x y) (f : W → W) :
    let u := ledger f x
    let q := precision x
    let k := weight f x y
    u.first.price q = q*(2^(3*span x)-k) ∧ u.second.price q=q*k ∧
    u.total q=fullPrice x ∧
    u.first.price q+q*k=fullPrice x ∧
    (∀ v : PNP.Replay.Book (3*span x), PNP.Replay.Accurate v q → u.total q≤v.total q) := by
  obtain ⟨_,_,_,a,b,g,t⟩ := settle f x
  rw [(mass c f).1] at a b
  exact ⟨a,b,g,by rw [←b];exact g,t⟩

theorem positive (c : Positive.compiled x y) : 0<beta (returnMap x y) ↔ x∈SAT3 := by
  have e := (mass c Positive.self).1
  have n : x∉solved Positive.self := mt (Positive.self_test _ _).mp (outside x)
  rw [weight,ite_eq_right n] at e
  rw [←e,has_loss,copy_example]

theorem optimal (c : Positive.compiled x y) (b : Built x z) {h : W} (p : best x h) :
    let L := slots fullGate x y true false
    let R := returnMap x y
    Dropped L R h ∧ beta L=beta R+1 ∧ (∀ a, blocked L R a ↔ a=h) ∧
    (0<beta R ↔ x∈SAT3) ∧
    ∀ f : W → W, (ledger f x).second.price (precision x) =
      if x∈solved f then 0 else precision x * beta R := by
  have u := loss (D:=fullGate) c b (all_sound _ _) p
  refine ⟨u,u.rank,u.obstruction,positive c,fun f => ?_⟩
  rw [(bills c f).2.1,weight]
  split <;> simp

end
end KnotRoundTrip.Next.SlotSpace
