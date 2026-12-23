import ExpoReady
import Complexitylib.Classes.Hierarchy
import Complexitylib.Classes.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A genuine ordinary exponential-time control, using the already
pinned library model and the explicit clock. For every ordinary
polynomial decider, even one selected nonuniformly for a fixed
output rule, a fixed description prefix forces disagreement at
EVERY sufficiently large length. The rule itself is uniform. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
open Filter

def hard := TM.diagLang machine
def evaluator := TM.diagTM machine
def duration := TM.diagTime 5 limit

theorem correct : evaluator.DecidesInTime hard duration :=
  TM.diagTM_decidesInTime _ _ _ pinned (fun n => Nat.one_le_pow _ _ (by decide))

theorem upper (n : ℕ) : duration n≤791*((n+1)^2*(2^n+1)) :=
  TM.diagTime_le_poly 5 limit n

theorem large (n : ℕ) (h : 4≤n) : (n+1)^2*(2^n+1)≤2^(n^2) := by
  have a : n+1≤2^n := Nat.lt_two_pow_self
  have b : 2^n+1≤2^(n+1) := by
    rw [Nat.pow_succ 2 n];have r := Nat.one_le_pow n 2 (by decide);omega
  have k : n*2+(n+1)≤n^2 := by nlinarith
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) b).trans
    (by rw [←Nat.pow_mul,←Nat.pow_add];exact Nat.pow_le_pow_right (by decide) k)

theorem exponential : hard∈EXP := by
  have t : BigO (fun n => (n+1)^2*(2^n+1)) (fun n => 2^(n^2)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 4] with n hn
    simp only [Real.norm_natCast,one_mul]
    exact_mod_cast large n hn
  exact Set.mem_iUnion.mpr ⟨2,8,evaluator,duration,correct,
    (BigO.of_le upper).trans (BigO.const_mul_left 791 t)⟩

theorem beats (d : ℕ) : LittleO (·^d) limit := by
  unfold LittleO limit
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) d (by norm_num : (1:ℝ)<2)

theorem below {g : ℕ → ℕ} {d : ℕ} (h : BigO g (·^d)) :
    ∃ k, ∀ n, k≤n → g n≤limit n := by
  obtain ⟨k,u⟩ := (h.trans_littleO (beats d)).nat_mul_le 1
  exact ⟨k,fun n l => by simpa using u n l⟩

def opposite (L : Language) := ∃ v : W, ∀ y : W, v++y∈hard ↔ v++y∉L

theorem padded {L : Language} {q : ℕ} (M : TM q) {t : ℕ → ℕ} (h : M.DecidesInTime L t)
    (fit : ∃ k, ∀ n, k≤n → NTM.singleTapeSimTime q t n≤limit n) : opposite L := by
  obtain ⟨N,ok⟩ := TM.exists_singleTape_decidesInTime M h
  obtain ⟨k,l⟩ := fit
  let v := encodeDesc (TM.descOfTM N)
  have well := TM.descOfTM_wf N
  refine ⟨v++List.replicate k false,fun z => ?_⟩
  let y := List.replicate k false++z
  let x := v++y
  have len : k≤x.length := by simp only [x,y,List.length_append,List.length_replicate];omega
  have valid : TM.UTMBody.TerminatedRegion x :=
    TM.UTMBody.terminatedRegion_encodeDesc well (TM.UTMBody.descOfTM_entries_ne_nil N) y
  have run : (decodeDesc x).toTM.DecidesInTime L (NTM.singleTapeSimTime q t) := by
    rw [show x=encodeDesc (TM.descOfTM N)++y from rfl,decodeDesc_encodeDesc_append well]
    exact TM.descOfTM_decidesInTime N ok
  obtain ⟨c,s,b,d,z,i,o⟩ := run x
  have e := TM.diagTM_flips machine 5 limit pinned x valid s c
    (b.trans (l _ len)) d z
  rw [List.append_assoc]
  refine e.trans ?_
  exact ⟨fun g w => g (i w),fun t => by rw [o t];decide⟩

theorem against {L : Language} (h : L∈P) : opposite L := by
  obtain ⟨d,r,M,t,u,v⟩ := Set.mem_iUnion.mp h
  exact padded M u (below (NTM.singleTapeSimTime_bigO (k:=r) v))

theorem not_in {L : Language} (h : opposite L) : L≠hard := by
  rintro rfl
  obtain ⟨_,v⟩ := h
  exact iff_not_self (v [])

theorem slow : hard∉P := fun p => not_in (against p) rfl

end
end KnotRoundTrip.Next.Expo
