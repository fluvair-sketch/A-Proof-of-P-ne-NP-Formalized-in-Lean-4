import FWWeftNative

/-! Probe the original list, not an oracle label. At the first release
    the answer is one bit. It repairs the original half-open invoice
    for the two parity tests, if that extra read is available. -/
namespace FinalWeave.Weft
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process stride)
open _root_.CoastlineQ.Own.Cube.Observation (cover visible)
open Feedback.Native (defend)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open QuantDirection (target)
open scoped Classical
noncomputable section
variable {p z : Bits} {n E K : ℕ} {m : Cube.Machines} {s : Supply}
    {P : Pairs p n} {T V : Finset Bits} {S U : Finset (Slot E)}

variable {u : ℕ}

theorem literal (m : Cube.Machines) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (P : Pairs p n) (X : Input n) (i : Fin n) :
    answer m P X i=m.F (Complexity.pair p (P.row i (!(X i)))) := by
  have fa := m.allCases p _ ((Cube.mandatory_iff valid no).mp
    (Cube.member.mp (P.required i false)))
  have fb := m.allCases p _ ((Cube.mandatory_iff valid no).mp
    (Cube.member.mp (P.required i true)))
  unfold answer Query.result Query.ask
  rw [Query.printed _ (P.typed X) fa.2.1 fb.2.1]
  cases bit : X i
  · have present := P.atRow X i
    rw [bit] at present
    have bad : ¬Feedback.Native.agrees p (m.F (Complexity.pair p (P.row i false)))
        (P.first X) := fun h => (fa.2.2 _ fa.2.1).mpr rfl (h.2 _ present)
    rw [ite_eq_right bad];rfl
  have missing := P.missing X i
  rw [bit,Bool.not_true] at missing
  have ok : Feedback.Native.agrees p (m.F (Complexity.pair p (P.row i false))) (P.first X) :=
    ⟨fa.1,fun r h => (fa.pass valid r).mpr (fun e => missing (e ▸ h))⟩
  rw [ite_eq_left ok];rfl

def probeBit (a : Panel s m P z E) (i : Slot E) (x : Vec E) :=
  IndexSAT.reply s P (a.code x) (IndexSAT.probe (a.site i))

theorem via_bit (a : Panel s m P z E) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (x : Vec E) (i : Slot E) :
    answer m P (a.code x) (a.site i) =
      m.F (Complexity.pair p (P.row (a.site i) (!(probeBit a i x)))) := by
  rw [literal m valid no,probeBit,IndexSAT.one]

def decoder {Y : Type} (seen : Vec E → Y) (S U : Finset (Slot E)) :=
  ∃ d : Y → Mask.F × Mask.F, ∀ x, Mask.mass x=0 → d (seen x)=target S U x

theorem decode {Y : Type} (seen : Vec E → Y) (S U : Finset (Slot E))
    (h : ∀ x y, Mask.mass x=0 → Mask.mass y=0 → seen x=seen y →
      target S U x=target S U y) : decoder seen S U := by
  have each (y : Y) : ∃ v, ∀ x, Mask.mass x=0 → seen x=y → v=target S U x := by
    by_cases hit : ∃ x, Mask.mass x=0 ∧ seen x=y
    · obtain ⟨x,hx,eq⟩ := hit
      exact ⟨target S U x,fun z hz e => h x z hx hz (eq.trans e.symm)⟩
    exact ⟨(0,0),fun x hx e => (hit ⟨x,hx,e⟩).elim⟩
  choose d hd using each
  exact ⟨d,fun x hx => hd _ _ hx rfl⟩

def withProbe (a : Panel s m P z E) (w : Book E) (i : Slot E) (U : Finset (Slot E)) :=
  decoder (fun x => (signal w.first x,probeBit a i x)) {i} U ∧
  decoder (fun x => (signal w.second x,probeBit a i x)) {i} U

theorem rescue (a : Panel s m P z E) (w : Book E) (i : Slot E)
    (half : StopCross.both w U) : withProbe a w i U := by
  have side {Y : Type} (read : Vec E → Y)
      (ok : Angle.Resolves Mask.label read (StopParity.part U)) :
      decoder (fun x => (read x,probeBit a i x)) {i} U := by
    apply decode
    intro x y hx hy eq
    have first : x i=y i :=
      (a.probe x i).symm.trans ((congrArg Mask.bit (Prod.mk.inj eq).2).trans (a.probe y i))
    exact Prod.ext (by simpa [target,StopParity.part] using first)
      (ok x y (by simp [Mask.label,hx]) (by simp [Mask.label,hy]) (Prod.mk.inj eq).1)
  exact ⟨side _ half.1,side _ half.2⟩

theorem necessary {i j k : Slot E} (a : Panel s m P z E) (w : Book E)
    (ui : i∈U) (uj : j∈U) (ij : j≠i) (uk : k∉U) (wide : 2≤E)
    {q : ℕ} (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E)
    (half : StopCross.both w U) :
    ∃ x y : Vec E, MergeLimit.half x ∧ MergeLimit.half y ∧ collision w x y ∧
      StopParity.part U x=StopParity.part U y ∧ x i≠y i ∧ probeBit a i x≠probeBit a i y := by
  obtain ⟨x,y,hx,hy,hit,ne,_⟩ := adversary (Finset.singleton_subset_iff.mpr ui)
    (Finset.mem_singleton_self i) (show j∉({i} : Finset _) by simpa using ij)
    uj uk wide bits ok cheap
  have eq : StopParity.part U x=StopParity.part U y := by
    have l : Mask.label x=false := by simp [Mask.label,hx.1]
    have r : Mask.label y=false := by simp [Mask.label,hy.1]
    exact hit.elim (half.1 x y l r) (half.2 x y l r)
  have diff : x i≠y i := fun e => ne (Prod.ext (by simpa [target,StopParity.part] using e) eq)
  exact ⟨x,y,hx,hy,hit,eq,diff,fun e =>
    diff ((a.probe x i).symm.trans ((congrArg Mask.bit e).trans (a.probe y i)))⟩

end
end FinalWeave.Weft
#print axioms FinalWeave.Weft.literal
#print axioms FinalWeave.Weft.via_bit
#print axioms FinalWeave.Weft.rescue
#print axioms FinalWeave.Weft.necessary
