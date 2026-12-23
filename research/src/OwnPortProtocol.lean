import OwnPortBoard

/-! Raw addressed observations and general finite-valued context
queries may be interleaved in either order. The entire policy,
including its next query, can depend on all earlier answers.
There is no cost bound on computing a context value. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.CircuitCode
open PNP.Replay
open KnotRoundTrip.Next
open Needle (Bits)
open scoped Classical
noncomputable section

inductive Dialogue (Y : Type) : ℕ → ℕ → Type
  | stop {r h : ℕ} (out : Bits) : Dialogue Y r h
  | read {r h : ℕ} (slot : ℕ) (next : Option Bool → Dialogue Y r h) : Dialogue Y (r+1) h
  | ask {r h : ℕ} (ctx : Bits → Y) (next : Y → Dialogue Y r h) : Dialogue Y r (h+1)

namespace Dialogue
variable {Y Z : Type} {r h E : ℕ}

def run (w : Bits) : {a b : ℕ} → Dialogue Y a b → Bits
  | _,_,.stop ans => ans
  | _,_,.read k next => run w (next w[k]?)
  | _,_,.ask f next => run w (next (f w))

def call (p : Dialogue Y r h) (w : Bits) := run w p

private theorem split_count {I : Type} [Fintype Y] (S : Finset I) (f : I → Y) :
    S.card=∑ y : Y, (S.filter (fun i => f i=y)).card := by
  have part (y : Y) : (S.filter (fun i => f i=y)).card=∑ i∈S, if f i=y then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
  simp_rw [part]
  rw [Finset.sum_comm]
  simp

variable [Fintype Y] (b : Board E)

theorem capacity (positive : 0<Fintype.card Y) (p : Dialogue Y r h)
    (S : Finset (Slot E)) (ok : ∀ i∈S, p.call (b.codes i).encode=b.row i) :
    S.card≤Fintype.card Y^h*(r+1) := by
  induction p generalizing S with
  | @stop r h v =>
    have small : S.card≤1 := by
      apply Finset.card_le_one.mpr
      intro i a j c
      apply b.distinct
      exact (show v=b.row i from ok i a).symm.trans (ok j c)
    exact small.trans (by change 0<_;positivity)
  | @read r h k next ih =>
    let A := S.filter (fun i => b.site i≠k)
    have left : A.card≤Fintype.card Y^h*(r+1) := by
      apply ih (b.base[k]?)
      intro i hit
      obtain ⟨inside,ne⟩ := Finset.mem_filter.mp hit
      have actual := ok i inside
      rw [call,run,(b.single i).2.2.2 k (Ne.symm ne)] at actual
      exact actual
    have rest : (S.filter (fun i => ¬ b.site i≠k)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      exact b.sites ((not_not.mp (Finset.mem_filter.mp hi).2).trans
        (not_not.mp (Finset.mem_filter.mp hj).2).symm)
    rw [←Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i => b.site i≠k),
      Nat.mul_succ]
    exact Nat.add_le_add left (rest.trans (by change 0<_;positivity))
  | @ask r h ctx next ih =>
    let f := fun i => ctx (b.codes i).encode
    have branch (y : Y) : (S.filter (fun i => f i=y)).card≤Fintype.card Y^h*(r+1) := by
      apply ih y
      intro i hit
      obtain ⟨inside,e⟩ := Finset.mem_filter.mp hit
      rw [←e]
      exact ok i inside
    rw [split_count S f]
    apply (Finset.sum_le_sum (fun y _ => branch y)).trans
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,pow_succ',Nat.mul_assoc]

theorem all (positive : 0<Fintype.card Y) (p : Dialogue Y r h)
    (ok : ∀ i, p.call (b.codes i).encode=b.row i) :
    2^E≤Fintype.card Y^h*(r+1) := by
  have many := capacity b positive p Finset.univ (fun i _ => ok i)
  simpa only [Slot,Finset.card_univ,Fintype.card_fin] using many

theorem success (positive : 0<Fintype.card Y) (p : Dialogue Y r h) :
    (Finset.univ.filter fun i => p.call (b.codes i).encode=b.row i).card≤Fintype.card Y^h*(r+1) :=
  capacity b positive p _ (fun _ hi => (Finset.mem_filter.mp hi).2)

theorem trade (p : Dialogue Bool r h) (ok : ∀ i, p.call (b.codes i).encode=b.row i) :
    2^E≤2^h*(r+1) := by
  simpa only [Fintype.card_bool] using all b (by simp) p ok

theorem short_of_deficit (positive : 0<Fintype.card Y) (p : Dialogue Y r h)
    {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom
      Shore.body Shore.width F)
    (same : ∀ i, p.call (b.codes i).encode=F (pair b.page (b.codes i).encode))
    (deficit : Fintype.card Y^h*(r+1)<2^E) :
    ∃ i, Coast.Eligible Shore.dom
      Shore.body Shore.width b.page (b.codes i).encode := by
  have no : ¬∀ i, p.call (b.codes i).encode=b.row i :=
    fun ok => deficit.not_ge (all b positive p ok)
  obtain ⟨i,miss⟩ := not_forall.mp no
  exact ⟨i,b.extension audit i (fun e => miss ((same i).trans e))⟩

end Dialogue
end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.Dialogue.all
#print axioms CoastlineQ.Own.Port.Dialogue.trade
#print axioms CoastlineQ.Own.Port.Dialogue.short_of_deficit
