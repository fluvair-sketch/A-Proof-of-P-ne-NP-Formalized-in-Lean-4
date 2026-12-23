import SpotLedger

/-! Explicit coordinate transport for the original arithmetic tensor.
The two outside words in each raw triple stay *bit-for-bit fixed*.
Only the middle candidate is subject to the public involution. -/
namespace KnotRoundTrip.Next.Spot.Basis
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open PNP.Replay (Slot)
open Positive.Lap (ticket mid word)
open Shores (span)
open scoped Classical
noncomputable section

def act (s : Bool) (n : ℕ) (w : W) :=
  w.take n ++ (permute s ((w.drop n).take n) ++ (w.drop n).drop n)
def compute (s : Bool) (z : W) := act s (span (emit s (pairFst z))) (pairSnd z)

theorem efficient (s : Bool) : compute s∈FP := by
  have l := Shores.span_fp.comp (mem_FP_comp pairFst_mem_FP (fast s))
  have t := take_mem_FP pairSnd_mem_FP l
  have r := drop_mem_FP pairSnd_mem_FP l
  have m := mem_FP_comp (take_mem_FP r l) (permute_fp s)
  have f := Cobham.appendFn_mem_FP t (Cobham.appendFn_mem_FP m (drop_mem_FP r l))
  exact f

theorem split {n : ℕ} {a b c : W} (p : a.length=n) (q : b.length=n) (s : Bool) :
    act s n (a++(b++c))=a++(permute s b++c) := by
  have h : (a++(b++c)).drop n=b++c := by rw [←p,List.drop_left]
  have v : (a++(b++c)).take n=a := by rw [←p,List.take_left]
  rw [act,h,v,←q,List.drop_left,List.take_left]

theorem law (s : Bool) (n : ℕ) {w : W} (l : w.length=3*n) :
    (act s n w).length=3*n ∧ act s n (act s n w)=w := by
  let a := w.take n
  let b := (w.drop n).take n
  let c := (w.drop n).drop n
  have p : a.length=n := by rw [show a=w.take n from rfl,List.length_take,l];omega
  have q : b.length=n := by simp only [b,List.length_take,List.length_drop,l];omega
  have t : w=a++(b++c) := by rw [show b++c=w.drop n from List.take_append_drop _ _];exact
    (List.take_append_drop _ _).symm
  have u := (properties s b).1
  rw [t] at l ⊢
  rw [split p q,split p (u.trans q),(properties s b).2.2.2]
  simp only [List.length_append,u] at l ⊢
  exact ⟨l,True.intro⟩

theorem write {M N : ℕ} (s : Bool) (h : M=N) (i : Slot (3*M)) :
    ∃ j : Slot (3*N), word j=act s M (word i) := by
  refine Positive.Lap.onto ?_
  have e : (word i).length=3*M := List.length_ofFn
  exact (law _ _ e).1.trans (congrArg (3*·) h)

def atIndex {M N : ℕ} (s : Bool) (h : M=N) (i : Slot (3*M)) : Slot (3*N) :=
  (write s h i).choose

theorem coord {M N : ℕ} (s : Bool) (h : M=N) (i : Slot (3*M)) :
    word (atIndex s h i)=act s M (word i) := (write s h i).choose_spec

theorem reverse {M N : ℕ} (s : Bool) (h : M=N) :
    Function.LeftInverse (atIndex s h.symm) (atIndex s h) := by
  subst N
  intro i
  apply Positive.Lap.word_inj
  rw [coord,coord];exact (law s M List.length_ofFn).2

def change {M N : ℕ} (s : Bool) (h : M=N) : Slot (3*M) ≃ Slot (3*N) :=
  ⟨atIndex s h,atIndex s h.symm,reverse s h,reverse s h.symm⟩

theorem tickets {x y a : W} (s : Bool) (h : x.length=y.length) (m : a.length=span x) :
    act s (span x) (ticket x a)=ticket y (permute s a) := by
  rw [ticket,split (Positive.Lap.width _) m,ticket,Positive.Lap.probe,Positive.Lap.probe,h]
end
end KnotRoundTrip.Next.Spot.Basis
