import VLSignalFrequency

/-!
The slot counts, CP rank, tensor price, and actual 64-slot payment
on one fixed vector, all from the same candidate relation. The
unconstrained original payment is the same on both branches.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Residue BarrierRoundTrip
open DefectTensor (tags)
variable {q : ℕ} {U : Type} [Fintype U]

def payments (s : Weaving.Supply) (t : Run 6) (q : ℕ) (matchOne : Bool) :=
  {p | ∃ b : ArithmeticTransfer.Joint s 2, b.run=t ∧ b.precise q ∧
      (matchOne=true → holds q b.toBook) ∧ b.charge q=p}

theorem same_price (s : Weaving.Supply) (t : Run 6) (q : ℕ) :
    payments s t q true = costs false true q t := by
  ext p
  constructor
  · rintro ⟨b,r,h,v,e⟩
    exact ⟨b.toBook,⟨r,h,v rfl,by simp⟩,e⟩
  · rintro ⟨b,⟨r,h,v,_⟩,e⟩
    exact ⟨LapPrice.joint s b,r,h,fun _ => v,e⟩

theorem unmodified (s : Weaving.Supply) (t : Run 6) (hq : 7≤q) :
    IsLeast (payments s t q false) (q*64) := by
  obtain ⟨a,_,_,p,_⟩ := (fixed_spec t).2.2.2.2.2 q
  refine ⟨⟨LapPrice.joint s (fixed t),rfl,a,by simp,p⟩,?_⟩
  rintro _ ⟨b,_,h,_,rfl⟩
  exact Window.joint b hq h

theorem from_slots [Nonempty U] (V : U → Prop) (hq : 24≤q)
    (room : 2*Fintype.card U<2^q) :
    let gap : ℕ := if ∃ u,V u then 1 else 0
    (∀ u, (slice V u).submatrix place place=VerifierLift.tensor V (.inr u)) ∧
    IsGreatest (Set.range fun u => (tags (V u) true).card) (19+gap) ∧
    IsLeast {r | Width (VerifierLift.tensor V) r} (19+gap) ∧
    IsLeast {p | Pay (VerifierLift.tensor V) q p} (q*(19+gap)) ∧
    IsLeast (costs false true q (run V)) (q*64+gap) ∧
    (∀ s : Weaving.Supply, IsLeast (payments s (run V) q true) (q*64+gap) ∧
      IsLeast (payments s (run V) q false) (q*64)) := by
  have price := cost V (le_trans (by decide : 7≤24) hq) room
  have same : VerifierLift.optimum V=19+(if ∃ u,V u then 1 else 0) := by
    by_cases p : ∃ u,V u <;> simp [VerifierLift.optimum,VerifierLift.flag,p]
  have sizes := maximum_slots V
  rw [same] at sizes
  exact ⟨fun u => (actual_slice V u).1,sizes,price.1,price.2.1,price.2.2.1 true,
    fun s => ⟨by rw [same_price];exact price.2.2.1 true,unmodified _ _ (by omega)⟩⟩

theorem condition (s : Weaving.Supply) (V : U → Prop) (hq : 24≤q)
    (room : 2*Fintype.card U<2^q) :
    IsLeast (payments s (run V) q false) (q*64) ∧
    (q*64∈payments s (run V) q true ↔ ¬∃ u,V u) ∧
    (∀ b : ArithmeticTransfer.Joint s 2, b.precise q → ¬b.charge q<q*64) := by
  have h := (cost V (by omega : 7≤q) room).2.2.1 true
  rw [same_price]
  refine ⟨unmodified _ _ (by omega),?_,fun b x => not_lt.mpr
    (ArithmeticTransfer.joint_lower b (by decide) hq x)⟩
  constructor
  · intro p hit
    have low := h.2 p
    rw [ite_eq_left hit] at low
    omega
  · intro no
    rw [ite_eq_right no,add_zero] at h
    exact h.1

end
end VerifierLift.Signal
