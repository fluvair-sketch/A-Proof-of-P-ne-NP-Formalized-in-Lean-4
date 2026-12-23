import TicketRead

/-! Two's complement on a fixed block. At bit i negate the input bit
exactly when some lower bit is already set. This involves only
polynomially many random-access tests even for exponential counts. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

def below (p : ℕ → Bool) (i : ℕ) : Prop := ∃ j < i, p j=true
def negate (p : ℕ → Bool) (i : ℕ) := if below p i then !(p i) else p i

theorem next (a i : ℕ) :
    below a.testBit (i+1) ↔ a%2=1 ∨ below (a/2).testBit i := by
  constructor
  · rintro ⟨(_|j),h,g⟩
    · exact .inl (Nat.mod_two_eq_one_iff_testBit_zero.mpr g)
    rw [Nat.testBit_succ] at g
    exact .inr ⟨j,by omega,g⟩
  rintro (h|⟨j,l,f⟩)
  · exact ⟨0,by omega,Nat.mod_two_eq_one_iff_testBit_zero.mp h⟩
  exact ⟨j+1,by omega,by rwa [Nat.testBit_add_one]⟩

theorem complement (a b i : ℕ) (u : 2^(i+1) ∣ a+b+1) :
    b.testBit i = !a.testBit i := by
  induction i generalizing a b with
  | zero =>
    obtain ⟨k,g⟩ := u
    change a+b+1=2*k at g
    rw [Nat.testBit_zero,Nat.testBit_zero,Bool.eq_iff_iff]
    simp;omega
  | succ i ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ]
    apply ih
    obtain ⟨k,g⟩ := u
    rw [pow_succ 2 (i+1),mul_right_comm] at g
    exact ⟨k,by omega⟩

theorem two_complement (a b i : ℕ) (u : 2^(i+1)∣a+b) :
    b.testBit i = negate a.testBit i := by
  induction i generalizing a b with
  | zero =>
    obtain ⟨k,g⟩ := u
    change a+b=2*k at g
    simp [negate,below]
    omega
  | succ i ih =>
    obtain ⟨k,g⟩ := u
    rw [pow_succ 2 (i+1),mul_right_comm] at g
    rw [negate,next,Nat.testBit_succ,Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one a with p|p
    · rw [or_iff_right (by omega : ¬a%2=1)]
      exact ih (a/2) (b/2) ⟨k,by omega⟩
    rw [ite_eq_left (.inl p)]
    exact complement _ _ _ ⟨k,by omega⟩

def width (x : W) := extra x+1
def shift (x : W) := extra x+2
def raw (x : W) := (List.range (span x+1)).map (rank x).testBit
def truth (x : W) := (List.range (width x)).map (assignments x).testBit
def bitAt (x r : W) (i : ℕ) := Assignment.get r (i+shift x)
def extract (x r : W) := (List.range (width x)).map (negate (bitAt x r))

theorem bit_eq {i : ℕ} (h : i<width x) :
    bitAt x (raw x) i=(rank x/unit x).testBit i := by
  have t : i+shift x<span x+1 := by unfold shift span;unfold width extra at *;omega
  unfold shift at t
  simp [bitAt,raw,Assignment.get,t,unit,shift,Nat.testBit_div_two_pow]

theorem machine_value (x : W) : extract x (raw x)=truth x := by
  apply List.map_congr_left
  intro i m
  have l := List.mem_range.mp m
  have e : 2^(i+1)∣rank x/unit x + assignments x :=
    dvd_trans (pow_dvd_pow _ (show i+1≤extra x+1 from l)) (factor x).2
  have v : below (bitAt x (raw x)) i ↔ below (rank x/unit x).testBit i := by
    unfold below
    apply exists_congr
    intro j
    exact and_congr_right fun t => by rw [bit_eq (t.trans l)]
  rw [two_complement _ _ _ e,negate,negate,bit_eq l,v]

end
end KnotRoundTrip.Next.Tickets
