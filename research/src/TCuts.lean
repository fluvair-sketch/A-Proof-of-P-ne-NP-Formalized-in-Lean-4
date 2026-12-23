import TCounting
import NFast

/-! Many distinct physical cuts of the actual paired input. No padding
is inserted into the machine tape: the separation is the suffix of the
formula and the delimiter already present in Complexity.pair. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge PNP.TriangleSimulation
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Fan (Rule width count Plan panel common longSize label input)
open scoped Classical
noncomputable section

variable {n t : ℕ}

theorem west_pair {u a b : W} {k : ℕ} (h : k≤(delimit u).length)
    {i : ℤ} (hit : west k i=true) :
    symbolAt (pair u b) i=symbolAt (pair u a) i := by
  cases i with
  | negSucc i => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j =>
      have l : j<(delimit u).length := by simp [west] at hit;omega
      simp only [pair,symbolAt,List.getElem?_append_left l]

theorem right_piece {s u v : W} {k : ℕ} (h : u.length=v.length) (lo : u.length ≤ k)
    {i : ℤ} (hit : west k i=false) :
    symbolAt (u++s) i=symbolAt (v++s) i := by
  cases i with
  | negSucc i => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j =>
      have l : u.length ≤ j := by simp [west] at hit;omega
      have r : v.length ≤ j := h ▸ l
      simp only [symbolAt,List.getElem?_append_right l,List.getElem?_append_right r,h]

theorem split (u c a : W) : pair (u++c) a=doubleBits u++pair c a := by
  simp only [pair,delimit,doubleBits,List.flatMap_append,List.append_assoc]

def spanGap (n : ℕ) := 80*n^3
def startGap (n : ℕ) := 2*longSize n-spanGap n
def boundary (n : ℕ) (i : Fin (spanGap n)) : ℤ := ↑(startGap n+i.val)

theorem distinct (n : ℕ) : Function.Injective (boundary n) := by
  intro a b e
  exact Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp e))

theorem bounds (r : Rule n) (i : Fin (spanGap n)) :
    startGap n+i.val ≤ (delimit (panel r)).length := by
  have m := i.isLt
  rw [delimit_length,Fan.long]
  unfold startGap spanGap longSize at *;omega

theorem east_pair (r r' : Rule n) (a : W)
    (i : Fin (spanGap n)) {j : ℤ} (h : west (boundary n i) j=false) :
    symbolAt (pair (panel r) a) j=symbolAt (pair (panel r') a) j := by
  obtain ⟨⟨u,e⟩,l⟩ := Fan.common_tail r
  obtain ⟨⟨v,f⟩,_⟩ := Fan.common_tail r'
  have s := Fan.long r
  have t := Fan.long r'
  rw [e,List.length_append] at s
  rw [f,List.length_append] at t
  rw [e,f,split,split]
  exact right_piece (by rw [doubleBits_length,doubleBits_length];omega)
    (k:=startGap n+i.val) (by rw [doubleBits_length];unfold startGap spanGap;omega) h

theorem replace (P : OneHead) (r r' : Rule n) (a b : W) (i : Fin (spanGap n)) :
    Mix P (boundary n i) true
      (P.start (pair (panel r) a)) (P.start (pair (panel r') b)) (P.start (pair (panel r) b)) := by
  have l : west (boundary n i) 0=true := by simp [west,boundary]; omega
  refine ⟨l,l,rfl,rfl,?_,?_⟩
  · intro j k
    have e := west_pair (a:=a) (b:=b) (bounds r i) k
    exact ⟨e,congrArg P.seed e⟩
  intro j k
  have e := east_pair r r' b i k
  exact ⟨e,congrArg P.seed e⟩

def fullSize (t : ℕ) := 4*longSize (count t)+8

theorem length (v : Fan.Row t) (p : Plan t) (w : Fan.Row t) :
    (pair (input v p) (label w)).length=fullSize t := by
  have eq : (label w).length=Shores.span (input w p) :=
    (Fan.highest (Fan.make w p)).1.1
  rw [pair_length,eq,Shores.span,Fan.long,Fan.long,fullSize]
  omega

theorem fraction (t : ℕ) (h : 0<t) :
    0<spanGap (count t) ∧ fullSize t ≤ 110*spanGap (count t) := by
  have p : 0<count t := Nat.mul_pos (by omega) (by unfold width;omega)
  let n := count t
  have u : 1≤n := p
  have b : n≤n^2 := by nlinarith
  have c : n^2≤n^3 := by rw [pow_succ];exact Nat.le_mul_of_pos_right _ p
  change 0<spanGap n ∧ 4*longSize n+8 ≤ 110*spanGap n
  unfold spanGap longSize;omega

end
end KnotRoundTrip.Next.Tape
