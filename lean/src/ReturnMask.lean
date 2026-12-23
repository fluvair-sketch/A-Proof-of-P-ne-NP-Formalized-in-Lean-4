import ReturnSample

/-!
One distance test covers the receipt and all 8-bit headers on
the two original boards. The high lengths need not be evaluated:
modulo 4B their base radii are 34 and 46. All changing positions
have one-based indices in the interval [2B+49,2B+84] modulo 4B.
-/
namespace Elevator.ReturnSample
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

def roomy (n h : ℕ) := 2*(h+47)^2 ≤ B n
def baseOK (n R : ℕ) := R%(4*B n)=34 ∨ R%(4*B n)=46
def zone (n j : ℕ) := 2*B n+49≤(j+1)%(4*B n) ∧ (j+1)%(4*B n)≤2*B n+84
theorem period (n : ℕ) : 4*B n=2^(n+16) := by
  rw [show n+16=2+(n+14) by omega,Nat.pow_add];rfl

theorem mask {n h R j r s d : ℕ} (enough : roomy n h) (base : baseOK n R) (atJ : zone n j)
    (le : d≤h+1) (rate : r=R+d ∨ r=(R+d)^2) (idx : 2*s+j+1=r) :
    s &&& r ≠ s := by
  intro m
  have lower := lower n
  unfold baseOK at base
  unfold roomy at enough
  unfold zone at atJ
  have hs : s%(4*B n)≤r%(4*B n) := by
    rw [period]
    have sub := congrArg (fun z : ℕ => z%2^(n+16)) m
    change (s &&& r)%2^(n+16)=s%2^(n+16) at sub
    rw [Nat.and_mod_two_pow] at sub
    exact sub ▸ (Nat.and_le_right : s%2^(n+16) &&& (r%2^(n+16)) ≤ r%2^(n+16))
  have large : h+47≤(h+47)^2 := by
    rw [sq];exact Nat.le_mul_of_pos_left _ (by omega)
  have low : (R+d)%(4*B n) = R%(4*B n)+d := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show d<4*B n by omega),
      Nat.mod_eq_of_lt (show R%(4*B n)+d<4*B n by omega)]
  have bound : 2*(r%(4*B n))≤B n := by
    rcases rate with e|e
    · rw [e,low];omega
    · have small := Nat.pow_le_pow_left (show R%(4*B n)+d≤h+47 by omega) 2
      rw [e,Nat.pow_mod,low,Nat.mod_eq_of_lt (show (R%(4*B n)+d)^2<4*B n by omega)]
      omega
  have e := congrArg (fun t : ℕ => t%(4*B n)) idx
  change (2*s+j+1)%(4*B n)=r%(4*B n) at e
  rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod,
    Nat.mod_eq_of_lt (show 2<4*B n by omega),
    Nat.mod_eq_of_lt (show 2*(s%(4*B n))<4*B n by omega),
    Nat.mod_eq_of_lt (show 2*(s%(4*B n))+(j+1)%(4*B n)<4*B n by omega)] at e
  omega

theorem shifted {n R j : ℕ} (base : baseOK n R)
    (a : R+2*B n≤j+(1008*B n-14)) (b : j+(1008*B n-14)<R+2*B n+24) :
    zone n j := by
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le a
  have big := lower n
  have lt : u<24 := by omega
  have eq : (j+1)%(4*B n)=R%(4*B n)+(2*B n+15+u) := by
    have same : j+1+252*(4*B n)=R+(2*B n+15+u) := by omega
    unfold baseOK at base
    rw [← Nat.add_mul_mod_self_right (j+1) 252 (4*B n),same,Nat.add_mod,
      Nat.mod_eq_of_lt (show 2*B n+15+u < 4*B n by omega),
      Nat.mod_eq_of_lt (show R%(4*B n)+(2*B n+15+u)<4*B n by omega)]
  unfold baseOK at base
  unfold zone
  omega

theorem inside {n j x : ℕ} (base : baseOK n (2*x+12+(1008*B n-14)))
    (lo : 2*x+2+(10+2*B n)≤j) (hi : j<2*x+2+(10+2*B n)+24) : zone n j :=
  shifted base (by omega) (by omega)

set_option maxHeartbeats 600000 in
theorem window (n h : ℕ) (x l a b tail : W)
    (enough : roomy n h) (header : l.length=10+2*B n)
    (widthA : a.length=24) (widthB : b.length=24)
    (size : (l++a++tail).length=8+(1008*B n-14))
    (base : baseOK n (2*x.length+12+(1008*B n-14))) :
    Elevator.Context.past 2 h (x,l++a++tail) (x,l++b++tail) := by
  let R := 2*x.length+12+(1008*B n-14)
  let A := l++a++tail
  let C := l++b++tail
  have same : A.length=C.length := by
    simp only [A,C,List.length_append,widthA,widthB]
  have sizeA : A.length=8+(1008*B n-14) := size
  have prefixEq (u t : W) : pair x (l++u++tail++t)=pair x l++u++(tail++t) := by
    simp only [pair,List.append_assoc]
  have all (t : W) (short : t.length≤h+1) :
      view 2 (x,A++t)=view 2 (x,C++t) := by
    apply MaskedCone.same x (A++t) (C++t) (by simp only [pair_length,List.length_append,same])
    intro j _ diff r rate s idx
    have lengthR : (pair x (A++t)).length+2=R+t.length := by
      rw [pair_length,List.length_append,sizeA]
      unfold R;omega
    rw [lengthR] at rate
    apply mask (d:=t.length) enough base _ short rate idx
    unfold A C at diff
    rw [prefixEq,prefixEq] at diff
    have lo : (pair x l).length≤j := by
      by_contra! small
      rw [List.getElem?_append_left (show j<(pair x l++a).length by rw [List.length_append];omega),
        List.getElem?_append_left small,
        List.getElem?_append_left (show j<(pair x l++b).length by rw [List.length_append];omega),
        List.getElem?_append_left small] at diff
      contradiction
    have hi : j<(pair x l).length+24 := by
      by_contra! big
      rw [List.getElem?_append_right (show (pair x l++a).length≤j by rw [List.length_append,widthA];omega),
        List.getElem?_append_right (show (pair x l++b).length≤j by rw [List.length_append,widthB];omega),
        List.length_append,List.length_append,widthA,widthB] at diff
      contradiction
    rw [pair_length,header] at lo hi
    exact inside base lo hi
  intro t short
  refine Prod.ext (all _ (by omega)) (funext fun d => ?_)
  have eq := all (t++[d]) (by simpa using short)
  rw [← List.append_assoc A,← List.append_assoc C] at eq
  exact eq

end
end Elevator.ReturnSample
#print axioms Elevator.ReturnSample.mask
#print axioms Elevator.ReturnSample.shifted
#print axioms Elevator.ReturnSample.window
