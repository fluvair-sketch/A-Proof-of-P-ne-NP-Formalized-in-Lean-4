import VLDuoMaximum

/-!
The arithmetic endpoint on the active pair alone. Every nonzero
step up to q-1 can be chosen before the proposed reader. Either the
new and old return tests both expose a failed local row or neither
does. No decrease below the original 64q is claimed.
-/
namespace VerifierLift.Duo
noncomputable section
open scoped Classical
open Complexity PNP Replay BarrierRoundTrip
open Signal (I delta)
variable {r : Run 6} {q c h : ℕ}

theorem complete_range (eq : DefectBill.change r=delta c) (hq : 7≤q) (literal : Bool) (h : ℕ) :
    (∃ t, IsLeast (costs false literal q (point t) r) (q*64+h)) ↔ h≤top q c := by
  constructor
  · rintro ⟨t,price'⟩
    have e := IsLeast.unique price' (exact_price eq hq t false literal)
    simp only [price,Bool.false_eq_true,ite_false,add_right_inj] at e
    exact e.trans_le (depth_le _ _ _)
  · intro l
    obtain ⟨t,e⟩ := every (by omega : 2≤q) l
    have a := exact_price eq hq t false literal
    refine ⟨t,?_⟩
    simpa only [price,Bool.false_eq_true,ite_false,e] using a

theorem detects (eq : DefectBill.change r=delta c) (hq : 7≤q) :
    (∃ t, q*64∉costs false true q (point t) r) ↔
    q*64∉Signal.costs false true q r := by
  have single := Signal.periodic eq hq false true
  by_cases wrap : 2^q∣2*c
  · rw [ite_eq_left wrap,add_zero] at single
    have none : ¬∃ t, q*64∉costs false true q (point t) r := by
      rintro ⟨t,err⟩
      have a := depth_le q t c
      rw [top_zero.mpr wrap] at a
      have z := exact_price eq hq t false true
      exact err (by simpa [price,Nat.eq_zero_of_le_zero a] using z.1)
    exact iff_of_false none (fun h => h single.1)
  · rw [ite_eq_right wrap,ite_eq_right (by decide : ¬false=true)] at single
    have lo : 1≤top q c := Nat.pos_of_ne_zero (mt top_zero.mp wrap)
    obtain ⟨t,u⟩ := (complete_range eq hq true _).mpr lo
    exact iff_of_true ⟨t,fun a => Nat.not_succ_le_self _ (u.2 a)⟩
      (fun a => Nat.not_succ_le_self _ (single.2 a))

def original (s : Weaving.Supply) (q : ℕ) (x : Residue.Z I) (t : Run 6) :=
  {p | ∃ v : ArithmeticTransfer.Joint s 2,
    v.run=t ∧ v.precise q ∧ agrees x q v.toBook ∧ v.charge q=p}

theorem original_eq (s : Weaving.Supply) (q : ℕ) (x : Residue.Z I) (r : Run 6) :
    original s q x r=costs false true q x r := by
  ext p
  constructor
  · rintro ⟨v,e,h,t,g⟩
    exact ⟨v.toBook,⟨e,h,t,by simp⟩,g⟩
  · rintro ⟨v,⟨e,h,t,_⟩,g⟩
    exact ⟨LapPrice.joint s v,e,h,t,g⟩

theorem joint (s : Weaving.Supply) (eq : DefectBill.change r=delta c)
    (hq : 24≤q) (t : ℕ) :
    IsLeast (original s q (point t) r) (q*64+depth q t (c*t)) ∧
    IsLeast (Signal.payments s r q false) (q*64) := by
  rw [original_eq]
  exact ⟨exact_price eq (by omega) t false true,Signal.unmodified s r (by omega)⟩

open LivePairs (Query)
def schedule (r : Transfer.Reader) (x : Query) := Signal.run (Signal.check (Signal.answer r) x)
def readCosts (h : ℕ) (r : Transfer.Reader) (x : Query) :=
  costs false true 24 (point (tune h)) (schedule r x)

theorem branch (small : h<24) (r : Transfer.Reader) (x : Query) :
    IsLeast (readCosts h r x)
      (1536+if Single.law (Signal.answer r) x then 0 else h) := by
  let V := Signal.check (Signal.answer r) x
  have e : DefectBill.change (schedule r x)=delta (Signal.count V) := Signal.actual_run V
  by_cases ok : Single.law (Signal.answer r) x
  · have a : Signal.count V=0 := by simp [Signal.count,V,Signal.check,ok]
    rw [a] at e
    have t := exact_price e (by decide : 7≤24) (tune h) false true
    have z : depth 24 (tune h) (0*tune h)=0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' _ (Or.inr (by simp)))
    rw [price,ite_eq_right (by decide : ¬false=true),z] at t
    rw [ite_eq_left ok]
    exact t
  · have a : Signal.count V=1 := by simp [Signal.count,V,Signal.check,ok]
    rw [a] at e
    rw [ite_eq_right ok]
    exact (range e (by decide : 7≤24) small _).1

theorem criterion (pos : 0<h) (small : h<24) :
    ArithmeticTransfer.SourceTransfer ↔
      ∀ r : Transfer.Reader, ∃ x, IsLeast (readCosts h r x) (1536+h) := by
  rw [Signal.criterion.1]
  apply forall_congr'
  intro r
  apply exists_congr
  intro x
  rw [(Signal.step _ _).1]
  have val := branch small r x
  constructor
  · intro e; rwa [ite_eq_right e] at val
  · intro p e
    rw [ite_eq_left e] at val
    have z := IsLeast.unique val p
    omega

theorem finite (s : Weaving.Supply) (h : ℕ) (small : h<24) (x : Query) :
    IsLeast (original s 24 (point (tune h)) (schedule s.reader x)) 1536 := by
  rw [original_eq]
  have z := branch small s.reader x
  have ok := (Signal.step _ _).2.mp ((Signal.reader _).mpr s.correct x)
  rw [ite_eq_left ok,add_zero] at z
  exact z

end
end VerifierLift.Duo
