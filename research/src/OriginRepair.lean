import OriginExpense

/-! Two-sided correction for promise separators. Count exactly the compulsory false negatives and the live compulsory false positives. A non-live upper violation is harmless because it can never enter a KEEP premise. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open KnotRoundTrip.Next.Coast
variable {C : RawCircuit} {D E : Finset Bits} {w n : ℕ}

def missed (P : Packet) (L : Set Bits) (C : RawCircuit) : Finset Bits :=
  (words (width P.w)).filter (fun z => z∈L ∧ z∉allowed C)
def extra (P : Packet) (U : Set Bits) (C : RawCircuit) := lost P (allowed C) U
def errors (P : Packet) (L U : Set Bits) (C : RawCircuit) :=
  (missed P L C).card+(extra P U C).card

theorem missed_iff :
    z∈missed P A C ↔ z.length=width P.w ∧ z∈A ∧ z∉allowed C := by
  rw [missed,Finset.mem_filter,words_iff]
theorem extra_iff :
    z∈extra P B C ↔ active P z ∧ z∈allowed C ∧ z∉B := mem_lost
theorem disjoint_errors (P : Packet) (A B : Set Bits) (C : RawCircuit) :
    Disjoint (missed P A C) (extra P B C) := by
  rw [Finset.disjoint_left]
  exact fun _ a b => (missed_iff.mp a).2.2 (extra_iff.mp b).2.1

def fixCost (w g k : ℕ) := g+5+(6*w+5)*k
theorem patch (pos : 0<w) (wf : C.WellFormed w)
    (d : ∀ i∈D, i.length=w) (e : ∀ i∈E, i.length=w) :
    ∃ R : RawCircuit, R.WellFormed w ∧ R.length≤fixCost w (baseCost C) (D.card+E.card) ∧
      ∀ z : Bits, z.length=w → (z∈allowed R ↔ (z∈allowed C ∧ z∉E) ∨ z∈D) := by
  obtain ⟨C',t,q,f⟩ := base wf
  obtain ⟨G,s,wg,g⟩ := build pos t e
  obtain ⟨F,b,m,p⟩ := formula d
  have v : Groups.legal w (.neg F) := by simpa [Groups.legal,BoolFormula.vars] using b
  obtain ⟨y,h,a⟩ := Raw.render w (.neg F) pos v
  obtain ⟨R,r,x,o⟩ := Raw.disjunction s y
  refine ⟨R,r,?_,fun z u => ?_⟩
  · simp only [BoolFormula.size] at h
    unfold widthCost at wg
    unfold fixCost
    rw [Nat.mul_add]
    omega
  change Binary.observe R z=true ↔ _
  rw [o z u,Bool.or_eq_true,a z u]
  have nz : (BoolFormula.neg F).eval (Table.atBit z)=true ↔ z∈D := by
    simp only [BoolFormula.eval,Bool.not_eq_true',←Bool.not_eq_true,p z u,not_not]
  rw [nz]
  exact or_congr ((g _ u).trans (and_congr (f z u) Iff.rfl)) Iff.rfl

def Between (P : Packet) (R : RawCircuit) (L U : Set Bits) :=
  (∀ z, z.length=width P.w → z∈L → z∈allowed R) ∧
  (∀ z, active P z → z∈allowed R → z∈U)
theorem corrected (wf : C.WellFormed (width P.w)) (sub : A⊆B) :
    ∃ R : RawCircuit, R.WellFormed (width P.w) ∧
      R.length≤fixCost (width P.w) (baseCost C) (errors P A B C) ∧ Between P R A B := by
  obtain ⟨R,w,m,t⟩ := patch (by unfold width;omega : 0<width P.w) wf
    (D:=missed P A C) (E:=extra P B C) (fun _ e => (missed_iff.mp e).1)
    (fun _ e => sized (extra_iff.mp e).1)
  refine ⟨R,w,m,fun z f g => ?_,fun z f g => ?_⟩
  · apply (t z f).mpr
    by_cases p : z∈allowed C
    · exact .inl ⟨p,fun h => (extra_iff.mp h).2.2 (sub g)⟩
    exact .inr (missed_iff.mpr ⟨f,g,p⟩)
  rcases (t z (sized f)).mp g with ⟨p,q⟩ | e
  · exact Classical.byContradiction fun h => q (extra_iff.mpr ⟨f,p,h⟩)
  exact sub (missed_iff.mp e).2.1

theorem safe_band {R : RawCircuit} (wf : R.WellFormed (width P.w))
    (fit : Between P R A B) (pad : H P B ⊆ A) :
    candidate P R := by
  have f : stable P (allowed R) := fun z h =>
    fit.1 z (printed h) (pad (uses fit.2 h))
  have v := (reference P _).mp f
  rw [Backward.encoded] at v
  exact ⟨wf,v⟩

theorem patch_price {R : RawCircuit} (w : P.w=2*n+3) (y : 0<n)
    (wf : R.WellFormed (width P.w))
    (r : R.length≤fixCost (width P.w) (baseCost C) k) :
    R.encode.length≤2*(size n C k)^2 := by
  have u : 6*width P.w+5≤256*n := by unfold width;omega
  have v := Nat.mul_le_mul_right k u
  have h : width P.w+R.length+2≤size n C k := by
    unfold fixCost at r
    unfold size
    rw [Nat.mul_add,Nat.mul_one]
    have e : width P.w ≤ 41*n := by unfold width;omega
    omega
  apply (RawCircuit.encode_length_le _ _ R rfl wf.2).trans
  apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))
  nlinarith

end
end CoastlineQ.Own.Origin
