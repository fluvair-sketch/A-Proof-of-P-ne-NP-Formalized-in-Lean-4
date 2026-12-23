import FlatSchedule

/-! A window may include any private column, including the low gate that must turn on in a paying copy. Restore a legitimate omitted-copy history without changing that window. A potential row is kept if the selected control pattern still validates its first two implications. -/
namespace KnotRoundTrip.Next.AnyTicket.Flat
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open Quartet (Window Four Obs four hub gateH gateY left right last)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {p q : Key} {s : Sample} {U : Window}
def H (z : W) (s : Sample) (p : Key) (j : ℕ) :=
  light s (label z p j) && decide (s.2.1=sign z j)
def Y (z : W) (s : Sample) (p : Key) (j : ℕ) :=
  H z s p j && decide (red p)
def works (z : W) (s : Sample) (b p : Key) (j : ℕ) :=
  gate b p (H z s p j) (Y z s p j)
instance works_dec (z : W) (s : Sample) (b p : Key) (j : ℕ) : Decidable (works z s b p j) := by
  unfold works;infer_instance

theorem gated (v : safe s (mark (label z p j))) :
    H z s p j=light s (label z p j) ∧ works z s s.1 p j := by
  have e : H z s p j=light s (label z p j) := by
    by_cases k : light s (label z p j)=true
    · have d : s.2.1=sign z j := (v.2 k).2
      simp [H,d]
    simp [H,Bool.eq_false_iff.mpr k]
  refine ⟨e,fun u => e.trans (v.1 u),fun k a => ?_⟩
  have r : red p := a.symm.trans (v.2 (e.symm.trans k)).1
  simp [Y,k,r]

def supply (z : W) (s : Sample) (b : Key) (p : Key) (j r : ℕ) :=
  if r=0 then s.2.1 else
  if works z s b p j then
    if r=1 then H z s p j else if r=2 then Y z s p j else false
  else decide (r=1 ∧ same2 b p)
def draw (z : W) (s : Sample) (b : Key) : TotalAssignment := fun i =>
  if i<3 then head b i else supply z s b (home i) (row i) (part i)
theorem front (z : W) (s : Sample) (b : Key) : key (draw z s b)=b := rfl
theorem plug (s : Sample) (b p : Key) (j : ℕ) (v : i<4) :
    draw z s b (cell p j i)=supply z s b p j i := by
  obtain ⟨l,a,c,d⟩ := at_cell p j v
  rw [draw,ite_eq_right (not_lt.mpr l),a,c,d]
theorem bit_at (s : Sample) (b p : Key) (j : ℕ) :
    draw z s b (data p j)=s.2.1 := (plug s b p j (by decide : 0<4)).trans rfl

theorem serviced (s : Sample) (z : W) (b : Key) : partialOK z b (draw z s b) := by
  refine ⟨front ..,fun p h j _ => ?_⟩
  have active : Y z s p j=true → AnyTicket.hit (draw z s b) z p j 0 := by
    intro k
    simp only [Y,H,Bool.and_eq_true,decide_eq_true_eq] at k
    rw [AnyTicket.hit,bit_at]
    exact k.1.2
  simp only [AnyTicket.valid,front,plug _ _ _ _ (show 1<4 by decide),
    plug _ _ _ _ (show 2<4 by decide),plug _ _ _ _ (show 3<4 by decide)]
  by_cases c : works z s b p j
  · have g : gate b p (H z s p j) (Y z s p j) := c
    norm_num [supply,c,g]
    tauto
  have bad : same2 b p → b.2.2=p.2.2 → False :=
    fun v a => h (Prod.ext v.1 (Prod.ext v.2 a)).symm
  norm_num [supply,c,gate]
  tauto

end
end KnotRoundTrip.Next.AnyTicket.Flat
