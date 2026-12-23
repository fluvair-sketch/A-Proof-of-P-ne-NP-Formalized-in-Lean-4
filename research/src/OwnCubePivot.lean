import OwnCubeToggle
import OwnCubeSource

/-! Reserve one genuine return transition for the unchanged circuit.
The remaining positions give a board of one-bit changes. Decoding the
time in each failed row separates the center from all board rows. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open PNP.Replay (Slot)
open Quant Port
open scoped Classical
noncomputable section

variable {j t u p E : ℕ} (A : TM j)

/-- Both the center and its neighbors come from the same guard on
the same physical run. The chosen return is itself a real KEEP row. -/
theorem pivot_at (pad : ℕ) {cf : Cfg j A.Q}
    (rep : Motion.Repeats (Physical.model A).predict u p)
    (start : u ≤ (Shore.page A pad).length)
    (run : A.reachesIn t (A.initCfg (Shore.page A pad)) cf) (pos : 0 < t)
    (clock : Bare.stopAt A pad t ≤ (Select.packet A pad).d)
    (money : (Bare.price A u p*((Shore.page A pad).length+t+1))^2 ≤ (Shore.page A pad).length^3)
    {i₀ : ℕ} (chosen : i₀ ∈ Bare.returnTimes A pad t) :
    ∃ (B : RawCircuit) (y : Bits), Bare.original A pad B ∧
      y.length = Shore.width (Shore.page A pad) ∧
      (∀ r, Shore.rawTest (Shore.page A pad) B.encode r ≠ [true] ↔ r = y) ∧
      Slice.Decoded (Select.packet A pad) i₀ y ∧ Bare.RealAt A pad i₀ y ∧
      ∀ i ∈ Bare.returnTimes A pad t, ∃ h C r,
        Bare.Single A pad B i h C r ∧ Bare.RealAt A pad i r := by
  let P := Select.packet A pad
  let H := Bare.stopAt A pad t
  let n := (Shore.page A pad).length
  let w := P.w
  let b := Plain.half j n t w
  have clk : w = 2*n+3 := Shore.time_level A pad
  have l : b ≤ w := min_le_left _ _
  obtain ⟨_,cap,f,path,live,count,small⟩ := Bare.exact_prefix A pad run pos
  obtain ⟨hit,_,room⟩ := Bare.trim A pad path clock small (Charge.pos ..)
  obtain ⟨time,head,deep,size⟩ := Plain.time_fits (j := j) (t := t) clk cap hit
  obtain ⟨D,wf,gates,read⟩ := Plain.compile (P := P) (F := Physical.model A)
    rep path (Bare.marked A pad) room (Select.codec A pad).fit hit head l time (start.trans deep.le)
  let R := min (Charge.span j n t) (2^w-1)
  have e : Bare.EndAt A pad H R f D := ⟨path,live,room,wf,read⟩
  let events := Motion.changes (Physical.model A) P.cfg H
  have billed (G : RawCircuit) (v : Bare.GoodCode P (Bare.budget P b D) G) :
      Bare.original A pad G := by
    have cost : G.length ≤ Bare.rate A u p*(w+2^b+R+events+1) := by
      rw [Bare.rate,Nat.add_mul,Nat.mul_assoc]
      apply v.2.trans
      exact Nat.add_le_add (Nat.mul_le_mul_left _ gates) (Nat.mul_le_mul_left _
        (show w+2^b+1 ≤ w+2^b+R+events+1 from Nat.add_le_add_right
          ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) 1))
    have invoice := Plain.invoice (j := j) (n := n) (t := t) clk size
      (min_le_left (Charge.span j n t) (2^w-1)) count cost
    exact ⟨v.1,(RawCircuit.encode_length_le _ _ G rfl v.1.2).trans (invoice.trans money)⟩
  obtain ⟨inside,z,pre,det,_⟩ := Bare.return_mem A pad run chosen
  obtain ⟨B,fee,base,select⟩ := Toggle.compile P H b (i₀+1) l time inside D wf
  obtain ⟨y,len,only,decoded,endCfg,step,row⟩ :=
    Bare.target_exact A pad e clock inside pre det base
  refine ⟨B,y,billed B fee,len,only,decoded,⟨z,endCfg,pre,step,row⟩,fun i mem => ?_⟩
  obtain ⟨lt,q,prior,faithful,_⟩ := Bare.return_mem A pad run mem
  obtain ⟨G,h,top,diff,observed⟩ := select i lt
  obtain ⟨r,width,bad,tag,a,move,actual⟩ :=
    Bare.target_exact A pad e clock lt prior faithful observed
  exact ⟨h,G,r,⟨billed G top,diff,width,bad,tag⟩,q,a,prior,move,actual⟩

variable (x : Qualified A)

private theorem assemble_pivot (R : Finset ℕ) {i₀ : ℕ} (chosen : i₀ ∈ R)
    (capacity : 2^E+1 ≤ R.card) {B : RawCircuit} {y : Bits}
    (fee : Bare.original A x.val B) (len : y.length = Shore.width (Shore.page A x.val))
    (only : ∀ r, Shore.rawTest (Shore.page A x.val) B.encode r ≠ [true] ↔ r = y)
    (decoded : Slice.Decoded (Select.packet A x.val) i₀ y)
    (gen : ∀ i ∈ R, ∃ h C r, Bare.Single A x.val B i h C r ∧ Bare.RealAt A x.val i r) :
    ∃ b : Board E, Origin A x b ∧ Center b ∧
      (∀ r, Shore.rawTest b.page b.base r ≠ [true] ↔ r = y) ∧
      y.length = Shore.width b.page ∧ ∀ i, b.row i ≠ y := by
  let D := R.erase i₀
  have room : 2^E ≤ D.card := by
    have size : D.card + 1 = R.card := Finset.card_erase_add_one chosen
    omega
  have select (i : ℕ) : ∃ k C r, i ∈ D →
      Bare.Single A x.val B i k C r ∧ Bare.RealAt A x.val i r := by
    by_cases m : i ∈ D
    · obtain ⟨k,C,r,item⟩ := gen i (Finset.mem_erase.mp m).2
      exact ⟨k,C,r,fun _ => item⟩
    exact ⟨0,[],[],fun bad => (m bad).elim⟩
  choose site G r valid using select
  have familyTest : Needle.Test A x D B.encode site G r :=
    ⟨fun i m => lift A x (valid i m).1 (valid i m).2⟩
  have apart (i : ℕ) (m : i ∈ D) : r i ≠ y := by
    intro eq
    have tag := (valid i m).1.2.2.2.2
    rw [eq] at tag
    exact (Finset.mem_erase.mp m).1 (Slice.unique tag decoded)
  let a : Slot E → ℕ := fun i => (D.equivFin.symm (Fin.castLE room i)).val
  have mem (i : Slot E) : a i ∈ D := (D.equivFin.symm (Fin.castLE room i)).property
  have inj : Function.Injective a := by
    intro i k eq
    have same := D.equivFin.symm.injective (Subtype.ext eq :
      D.equivFin.symm (Fin.castLE room i) = D.equivFin.symm (Fin.castLE room k))
    exact Fin.ext (congrArg (@Fin.val D.card) same)
  let b : Board E := {
    page := (family A).packet x
    valid := NativeSafety.uniformCompactDomain_own A x.val
    codes := fun i => G (a i)
    base := B.encode
    site := fun i => site (a i)
    row := fun i => r (a i)
    short := fun i => (familyTest.one _ (mem i)).2.1.1.2
    formed := fun i => (familyTest.one _ (mem i)).2.1.1.1
    single := fun i => (familyTest.one _ (mem i)).1
    sites := fun i k e => inj (familyTest.family.inj (mem i) (mem k) e)
    distinct := fun i k e => inj (familyTest.rows (mem i) (mem k) e)
    width := fun i => (familyTest.one _ (mem i)).2.1.2.1
    exactRow := fun i => (familyTest.one _ (mem i)).2.1.2.2 }
  have miss (i : Slot E) : b.row i ≠ y := apart _ (mem i)
  refine ⟨b,⟨rfl,a,inj,fun i => familyTest.one _ (mem i)⟩,
    ⟨fee.2,⟨B,?_,rfl⟩,?_⟩,only,len,miss⟩
  · have h := fee.1
    change B.WellFormed (Coast.Native.width (Shore.span A x.val)) at h
    rw [Shore.time_level] at h
    exact h
  intro i
  apply (Shore.applies _ _ _).mpr
  exact ⟨b.valid,Classical.byContradiction (fun fail => miss i ((only _).mp fail))⟩

theorem pivot (A : TM j) (active : A.qstart ≠ A.qhalt) :
    ∃ K N : ℕ, 0 < K ∧ ∀ x : Qualified A, N ≤ length A x →
      ∀ E : ℕ, K*(2^E+1) ≤ (length A x)^3 →
        ∃ b : Port.Board E, Port.Origin A x b ∧ Center b ∧
          ∃ y, (∀ r, Shore.rawTest b.page b.base r ≠ [true] ↔ r = y) ∧
            y.length = Shore.width b.page ∧ ∀ i, b.row i ≠ y := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  have pos : 0 < Bare.price A u p := by unfold Bare.price Plain.coeff; positivity
  obtain ⟨K,N,k,all⟩ := Bare.enough A _ u pos
  refine ⟨K,N,k,fun x l E room => ?_⟩
  obtain ⟨t,big,count,start,clock,pay⟩ := all x.val l
  have capacity : 2^E+1 ≤ (Bare.returnTimes A x.val t).card :=
    Nat.le_of_mul_le_mul_left (room.trans count) k
  obtain ⟨i₀,chosen⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) capacity)
  have more : Plain.price A u p ≤ Bare.price A u p := by
    unfold Bare.price Bare.rate Plain.price Plain.coeff
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have low : (Plain.price A u p*(length A x+t+1))^2 ≤ (length A x)^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ more) _).trans pay
  obtain ⟨f,run⟩ := Slice.initial_run A x active rep start low
  obtain ⟨B,y,fee,len,only,tag,_,gen⟩ := pivot_at A x.val rep start run (by omega) clock pay chosen
  obtain ⟨b,orig,center,hit,size,miss⟩ :=
    assemble_pivot A x _ chosen capacity fee len only tag gen
  exact ⟨b,orig,center,y,hit,size,miss⟩

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.pivot_at
#print axioms CoastlineQ.Own.Cube.pivot
