import OracleFresh

/-! Force a fresh wrong answer without touching the common public
sector. The new word is missed even by the adaptive computation.
All later stages that keep the stated finite level keep the error. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open OracleCompile (Job)

def sample (n : ℕ) := List.replicate n false
def budget (j : Job) (n : ℕ) := max (n+1) (time j n)
def misses (j : Job) (n : ℕ) (A : BooleanOracle) :=
  ¬(test j A (sample n)=true ↔ changes A n)

def clearAt (A : BooleanOracle) (n : ℕ) (x : W) :=
  if x.length=n+1 ∧ x.head?=some true then false else A x

theorem off (A : BooleanOracle) (n : ℕ) : ¬changes (clearAt A n) n := by
  rintro ⟨w,e,r⟩
  rw [clearAt,ite_eq_left ⟨by rw [List.length_cons,e],rfl⟩] at r
  contradiction

theorem alter {U A : BooleanOracle} {j : Job} {n m : ℕ} (fixed : exposes U A)
    (s : m<n) (t : time j n < 2^n) :
    ∃ B, exposes U B ∧ sameTo m A B ∧ misses j n B := by
  let C := clearAt A n
  have c : exposes U C := by
    intro w
    have f : (false::w).head?≠some true := by simp
    rw [show C (false::w)=clearAt A n (false::w) from rfl,clearAt,ite_eq_right (fun p => f p.2)]
    exact fixed _
  have a : sameTo m A C := by
    intro w l
    rw [show C w=clearAt A n w from rfl,clearAt,ite_eq_right (fun p => ?_)]
    have := p.1;omega
  by_cases r : test j C (sample n)=true
  · exact ⟨_,c,a,fun p => off A n (p.mp r)⟩
  let x := OracleCfg.init (n:=j.tapes) j.code.start (sample n)
  let S := calls j.code C (time j (sample n).length) x
  have h : S.card<2^n := by
    have l : (sample n).length=n := List.length_replicate
    exact (calls_small _ _ _ _).trans_lt (by rw [l];exact t)
  obtain ⟨v,e,k⟩ := fresh n S h
  let B : BooleanOracle := fun w => if w=true::v then true else C w
  have good : changes B n := ⟨v,e,ite_eq_left rfl⟩
  have u : test j C (sample n)=test j B (sample n) := by
    refine reliable _ _ _ (fun w p => ?_)
    exact (ite_eq_right (show w≠true::v from fun d => k (d ▸ p))).symm
  refine ⟨B,?_,?_,fun p => r (u.trans (p.mpr good))⟩
  · intro w
    exact (ite_eq_right (by simp : (false::w)≠(true::v))).trans (c _)
  intro w l
  have ne : w≠true::v := by
    intro d;rw [d,List.length_cons,e] at l;omega
  exact (a _ l).trans (ite_eq_right ne).symm

theorem preserved {A B : BooleanOracle} {j : Job} {n m : ℕ}
    (h : misses j n A) (p : budget j n≤m) (t : sameTo m A B) : misses j n B := by
  obtain ⟨l,r⟩ := max_le_iff.mp p
  have e : test j A (sample n)=test j B (sample n) := by
    apply local_test
    intro w u
    rw [sample,List.length_replicate] at u
    exact t w (u.le.trans r)
  have b : changes A n ↔ changes B n := by
    apply exists_congr
    intro v
    apply and_congr_right
    intro o
    rw [t (true::v) (by rw [List.length_cons,o];exact l)]
  rw [misses,←e,←b];exact h

end
end KnotRoundTrip.Next.OracleControl
