import GEndpoint
import JPayment

/-! A fixed five-component closure. The product consists of actual
words for the first channel, ordered by an enumeration of addresses.
Negative exponent means the inverse word; its sign is determined by the
parity of the address, never by the cost or the time. -/
namespace KnotRoundTrip.Next.TwistWord
open Complexity BarrierRoundTrip Brunnian
open Weave.OddCube (Corner)
open Thread (Built ports allowed)
open Stars (W)
open Sign (cut phase)
open Universal (Word value)
open scoped Classical
noncomputable section
variable {x y : W} {G : Type} [Group G]
def hot := emit (fun _ => true) four 0

theorem full {q : Flags} {r : Brunnian.Tree} {i : ℕ} (v : lit q r i) :
    emit q r i=emit (fun _ => true) r i := by
  induction r generalizing i with
  | leaf => rw [emit,emit,ite_eq_left ((leaf_only _ _).mp v),ite_eq_left rfl]
  | fork u t a b =>
    obtain ⟨l,h⟩ := (divide _ _ _ _).mp v
    rw [emit,emit,a l,b h]

theorem sign (a : W) : phase a=1 ∨ phase a= -1 := by
  unfold phase
  generalize List.count false a=k
  induction k with
  | zero => exact .inl rfl
  | succ k ih => rw [pow_succ];rcases ih with h|h <;> rw [h] <;> decide

def raw (x y : W) (d : W → Bool) (i : Corner) (a : W) :=
  link (cut x d) y a i false (Pinned.easy++a)
def atom (x y : W) (d : W → Bool) (i : Corner) (a : W) :=
  if phase a=1 then raw x y d i a else Universal.opposite (raw x y d i a)
def weight (x : W) (d : W → Bool) (a : W) : ℤ := if cut x d a then phase a else 0

theorem output (p : ℕ → G) (b : Built x y) (d : W → Bool) (i : Corner)
    {a : W} (q : a∈ports x) :
    value p (raw x y d i a)=if cut x d a then value p hot else 1 := by
  have e := guards (cut x d) y a i false (Pinned.easy++a)
  have pass : source y a i false (Pinned.easy++a) := Plain.present b.1 ((b.2.1 _).mpr (allowed.mp q)) i
  by_cases m : cut x d a=true
  · rw [ite_eq_left m,raw,link,full (e.mpr ⟨m,pass⟩)];rfl
  rw [ite_eq_right m,raw,link,← Brunnian.map,
    blank _ _ _ (fun t => m (e.mp t).1),map_one]

theorem power (p : ℕ → G) (b : Built x y) (d : W → Bool) (i : Corner)
    {a : W} (q : a∈ports x) :
    value p (atom x y d i a)=value p hot ^ weight x d a := by
  rw [atom,weight]
  rcases sign a with e|e <;> cases g : cut x d a <;>
    simp [Universal.reverse,output p b d i q,e,g]

theorem fold (p : ℕ → G) (b : Built x y) (d : W → Bool) (i : Corner)
    (L : List W) (ok : ∀ a∈L, a∈ports x) :
    value p (L.flatMap (atom x y d i))=value p hot ^ (L.map (weight x d)).sum := by
  induction L with
  | nil => simp [value]
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,Universal.join,zpow_add,
      power p b d i (ok a (List.mem_cons_self ..)),ih (fun z q => ok z (List.mem_cons_of_mem _ q))]

def braid (x y : W) (d : W → Bool) (i : Corner) :=
  (ports x).toList.flatMap (atom x y d i)

theorem normal (p : ℕ → G) (b : Built x y) (d : W → Bool) (i : Corner) :
    value p (braid x y d i)=value p hot ^ Sign.total x d := by
  rw [braid,fold p b d i _ (fun _ => Finset.mem_toList.mp)]
  have e : ((ports x).toList.map (weight x d)).sum=Sign.total x d := by
    rw [Finset.sum_map_toList,Sign.total,Thread.marks,Finset.sum_filter]
    rfl
  rw [e]

def shift (k : ℤ) := elem 0 4 k
theorem compose (a b : ℤ) : shift a*shift b=shift (a+b) := by
  apply Equiv.ext
  intro v
  change elem 0 4 a (elem 0 4 b v)=elem 0 4 (a+b) v
  rw [Brunnian.apply (by decide),Brunnian.apply (by decide),Brunnian.apply (by decide),
    Brunnian.add _ _ (by decide)]

theorem zero : shift 0=1 := by
  apply Equiv.ext
  intro v
  rw [shift,Brunnian.apply (by decide)];funext j;simp [put]

theorem translate (k : ℤ) : (shift 1)^k=shift k := by
  have nat (n : ℕ) : (shift 1)^n=shift n := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ,ih,compose,Nat.cast_add,Nat.cast_one]
  cases k with
  | ofNat n => exact (zpow_natCast _ _).trans (nat n)
  | negSucc n =>
    change shift 1^(-((n+1:ℕ):ℤ))=shift (-((n+1:ℕ):ℤ))
    rw [zpow_neg,zpow_natCast,nat]
    apply mul_left_cancel (a:=shift ((n+1:ℕ):ℤ))
    rw [mul_inv_cancel,compose,add_neg_cancel,zero]

theorem score (b : Built x y) (d : W → Bool) (i : Corner) :
    magnus 4 (braid x y d i)=Sign.total x d := by
  have e : value Brunnian.next hot=shift 1 := high _ four 0 (fun _ _ _ => rfl)
  rw [magnus,normal _ b,e,translate,shift,Brunnian.read (by decide)]

theorem empty (b : Built x y) (d : W → Bool) (i : Corner) :
    groupWord (braid x y d i)=1 ↔ Sign.Drops x d := by
  rw [Sign.drop]
  refine ⟨fun h => (score b d i).symm.trans (Brunnian.zero _ (by decide) _ h),fun h => ?_⟩
  rw [groupWord,normal _ b,h,zpow_zero]

end
end KnotRoundTrip.Next.TwistWord
