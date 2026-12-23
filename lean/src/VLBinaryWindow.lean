import VLBinaryParity

/-!
All paired words with formula and prefix lengths ≤ 14 have the
signatures of ten explicit positive queries. The only finite loop
in the upper bound on the binary markers is over the raw lengths.
It does not iterate over the 1,073,676,289 pairs.
-/
namespace VerifierLift.Binary
open BinaryLaws Cone Complexity PNP.TriangleSimulation
open LivePairs (Query view yes)
open Inventory (domain positive member on related)
open Complexity.SAT

theorem power (a : ℕ) (x : Line) :
    val (2^a) x = x (-((2^a:ℕ):ℤ))+x ((2^a:ℕ):ℤ) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    have sq : val (2*2^a) x=val (2^a) (fun j => x (2*j)) := by
      simpa only [val,mul_zero] using square x (2^a) 0
    rw [pow_succ',sq,ih,Nat.cast_mul,Nat.cast_ofNat,mul_neg]

theorem silent {u : Query} {a d : ℕ} (p : (raw u).length+2=2^a) (pos : 0<d) :
    tags u d=((1,1),0) := by
  have large := extent u pos
  have e : clock u d=2^(a*d) := by rw [clock,radius,p,pow_mul]
  rw [e] at large
  let r := 2^(a*d)
  have step : (raw u).length+2≤r := large
  have neg : -(r:ℤ)<0 := by omega
  have high : ((raw u).length:ℤ) < (r:ℤ) := by omega
  have up : symbolAt (raw u) (r:ℤ)=4 := by
    generalize r=R at step ⊢
    cases R with
    | zero => omega
    | succ n => simp [symbolAt,List.getElem?_eq_none (show (raw u).length≤n by omega)]
  have low : symbolAt (raw u) (-(r:ℤ))=2 := by
    generalize h : -(r:ℤ)=i at neg ⊢
    cases i with
    | ofNat n => change (n:ℤ)<0 at neg;omega
    | negSucc _ => rfl
  change ((val (clock u d) left,val (clock u d) (right (raw u).length)),
      val (clock u d) (active (raw u)))=_
  rw [e,power,power,power]
  change ((left (-r)+left r,right (raw u).length (-r)+right (raw u).length r),
      active (raw u) (-r)+active (raw u) r)=_
  simp [left,show r≠0 by omega,not_lt.mpr (show 0≤(r:ℤ) by omega),right,high,
    not_lt.mpr (show -(r:ℤ)≤(raw u).length by omega),active,low,up]

def audit (m : ℕ) :=
  let n := m+2
  let probe (r : ℕ) := (fast 12 r left, fast 12 r (right m))
  n=4 ∨ n=8 ∨ n=16 ∨ n=32 ∨ (probe n=(0,1) ∧ probe (n^2)=(0,0))

instance (m : ℕ) : Decidable (audit m) := by unfold audit;infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem finite_audit : ∀ m : Fin 43, audit (m.val+2) := by decide +kernel

theorem kinds (u : Query) (small : (raw u).length≤44) :
    (tags u 1=((1,1),0) ∧ tags u 2=((1,1),0)) ∨
    (marker (raw u).length 1=(0,1) ∧ marker (raw u).length 2=(0,0)) := by
  let m := (raw u).length
  have lo : 2≤m := by rw [show m=(raw u).length by rfl,raw,pair_length];omega
  have hi : m≤44 := small
  have a : audit m := by
    have z := finite_audit ⟨m-2,by omega⟩
    change audit (m-2+2) at z
    rwa [Nat.sub_add_cancel lo] at z
  have usePow {b : ℕ} (h : m+2=2^b) :
      tags u 1=((1,1),0) ∧ tags u 2=((1,1),0) :=
    ⟨silent h (by decide),silent h (by decide)⟩
  rcases a with e | e | e | e | ⟨a,b⟩
  · exact Or.inl (usePow (b:=2) e)
  · exact Or.inl (usePow (b:=3) e)
  · exact Or.inl (usePow (b:=4) e)
  · exact Or.inl (usePow (b:=5) e)
  · right
    have le : m+2<2^12 := by omega
    have le2 : (m+2)^2<2^12 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (show m+2≤46 by omega) 2) (by decide)
    change (fast 12 (m+2) left, fast 12 (m+2) (right m))=(0,1) at a
    change (fast 12 ((m+2)^2) left, fast 12 ((m+2)^2) (right m))=(0,0) at b
    rw [fast_correct _ _ _ le,fast_correct _ _ _ le] at a
    rw [fast_correct _ _ _ le2,fast_correct _ _ _ le2] at b
    exact ⟨by rw [marker,pow_one];exact a,b⟩

end VerifierLift.Binary
