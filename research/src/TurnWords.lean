import TicketGap
import CarryResult

/-! Each legal time address is one fixed-width bit string. Always
write exactly two crossings. The second sign tests the requested
event. This explicit geometric convention is additional. -/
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

def ways (n : ℕ) (p : W → Bool) := ((widthSet n).filter fun z => p z=true).card
def row (b : Bool) : Diagram := [true,b]
def side (b : Bool) (p : W → Bool) (z : W) := p (b::z)
def weave : ℕ → (W → Bool) → Diagram
  | 0,p => row (p [])
  | n+1,p => weave n (side false p)++weave n (side true p)

theorem paths (n : ℕ) (p : W → Bool) :
    ways (n+1) p=ways n (side false p)+ways n (side true p) := by
  let H := fun b => (widthSet n).filter fun z => side b p z=true
  let S := fun b => (H b).image (List.cons b)
  have e : ((widthSet (n+1)).filter fun z => p z=true)=S false∪S true := by
    ext v
    rcases v with _|⟨(_|_),u⟩ <;> simp [S,H,mem_image,Expo.mem] <;> exact fun _ => rfl
  have l : Disjoint (S false) (S true) := by
    apply disjoint_left.mpr
    intro z a b
    obtain ⟨s,_,rfl⟩ := mem_image.mp a
    obtain ⟨t,_,g⟩ := mem_image.mp b
    cases g
  have eq (b : Bool) : (S b).card=ways n (side b p) :=
    card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  rw [ways,e,card_union_of_disjoint l,eq,eq]

theorem populations (n : ℕ) (p : W → Bool) :
    (weave n p).length=2^(n+1) ∧ B2.exp (weave n p)=2*(ways n p:ℤ) := by
  induction n generalizing p with
  | zero =>
    have u : widthSet 0={[]} := by ext a;rw [Expo.mem,mem_singleton,List.length_eq_zero_iff]
    have eq : ways 0 p=if p [] then 1 else 0 := by
      rw [ways,u,Finset.filter_singleton];split <;> rfl
    rw [weave,eq]
    cases p [] <;> decide
  | succ n ih =>
    rw [weave,B2.stack,List.length_append,paths,(ih _).1,(ih _).1,(ih _).2,(ih _).2,
      pow_succ 2 (n+1),Nat.cast_add]
    constructor <;> ring

theorem cost (l : Diagram) : |B2.exp l|≤(l.length:ℤ) := by
  induction l with
  | nil => simp [B2.exp]
  | cons b l ih =>
    rw [B2.exp,List.length_cons,Nat.cast_add,Nat.cast_one,abs_le]
    have u := abs_le.mp ih
    cases b <;> simp only [B2.step,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem length_bound {d : Diagram} (h : B2.exp d=B2.exp (weave n p)) :
    2*ways n p≤d.length := by
  have e := cost d
  rw [h,(populations _ _).2,abs_of_nonneg (by positivity)] at e
  exact_mod_cast e

def shortest (n : ℕ) (p : W → Bool) := List.replicate (2*ways n p) true
theorem positive (n : ℕ) : B2.exp (List.replicate n true)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,B2.exp,ih];simp [B2.step,add_comm]

theorem optimal (n : ℕ) (p : W → Bool) :
    (shortest n p).length=2*ways n p ∧
    B2.exp (shortest n p)=B2.exp (weave n p) ∧
    ∀ d, B2.exp d=B2.exp (weave n p) → (shortest n p).length≤d.length := by
  simp only [shortest,List.length_replicate,positive,Nat.cast_mul,Nat.cast_ofNat]
  exact ⟨trivial,(populations n p).2.symm,fun _ h => length_bound h⟩

end
end KnotRoundTrip.Next.Turns
