import OwnCubeCross

/-! Produce the centered board from the same physical prefix of
any sufficiently large qualified self-page. We retain the complete
origin of each forced row in addition to the common center. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open PNP.Replay
open Quant Port
open scoped Classical
noncomputable section

variable {E j K t : ℕ} (A : TM j) (x : Qualified A)

theorem lift {B C : RawCircuit} {i k : ℕ} {r : Bits}
    (e : Bare.Single A x.val B i k C r) (edge : Bare.RealAt A x.val i r) :
    Needle.Single A x i B.encode k C r := by
  obtain ⟨z,y,path,move,actual⟩ := edge
  have wf : Slice.original A x C := by
    obtain ⟨ok,fee⟩ := e.1
    refine ⟨?_,fee⟩
    rw [Contest.compatible A x.val (x:=x) rfl]
    exact ok
  have only : Slice.Only A x r C := ⟨wf,e.2.2.1,e.2.2.2.1⟩
  have atReal : Slice.At (packet A x) i z y r := by
    unfold Slice.At at actual ⊢
    change Coast.Native.decodeTrialBits (k:=2) (Shore.span A x.val) (packet A x).state r=_ at actual
    rw [Shore.time_level] at actual
    exact actual
  exact ⟨e.2.1,only,z,y,C,path,move,atReal,only⟩

def Source (K : ℕ) :=
  ∃ (D : Finset ℕ) (B : RawCircuit) (site : ℕ → ℕ) (G : ℕ → RawCircuit) (r : ℕ → Bits),
    (length A x)^3≤K*D.card ∧ Bare.original A x.val B ∧
      Bare.Controls (Select.packet A x.val) (fun _ => False) B ∧
      Needle.Test A x D B.encode site G r ∧
      ∀ i∈D, Shore.rawTest ((family A).packet x) B.encode (r i)=[true]

theorem source (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x → Source A x K := by
  obtain ⟨u,p,rep⟩ := Motion.eventual (Physical.model A).predict
  have pos : 0<Bare.price A u p := by unfold Bare.price Plain.coeff;positivity
  obtain ⟨K,N,k,all⟩ := Bare.enough A _ u pos
  refine ⟨K,N,k,fun x l => ?_⟩
  obtain ⟨t,big,count,start,clock,pay⟩ := all x.val l
  have more : Plain.price A u p≤Bare.price A u p := by
    unfold Bare.price Bare.rate Plain.price Plain.coeff
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have low : (Plain.price A u p*(length A x+t+1))^2≤(length A x)^3 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ more) _).trans pay
  obtain ⟨f,run⟩ := Slice.initial_run A x active rep start low
  obtain ⟨B,ok,off,gen⟩ := Bare.construct A x.val (fun _ => False) rep start run (by omega) clock pay
  let D := Bare.returnTimes A x.val t
  have select (i : ℕ) : ∃ k C r, i∈D → Bare.Single A x.val B i k C r ∧ Bare.RealAt A x.val i r := by
    by_cases h : i∈D
    · obtain ⟨k,C,r,m⟩ := gen _ h
      exact ⟨k,C,r,fun _ => m⟩
    exact ⟨0,[],[],fun e => (h e).elim⟩
  choose site G r valid using select
  exact ⟨D,B,site,G,r,count,ok,off,⟨fun i m =>
    lift A x (valid i m).1 (valid i m).2⟩,fun i m => Bare.center_pass off (valid i m).1.2.2.2.2⟩

theorem board (start : Source A x K) (pos : 0<K) (room : K*2^E≤(length A x)^3) :
    ∃ b : Board E, Origin A x b ∧ Center b := by
  obtain ⟨D,B,s,c,r,many,fee,_,fam,pass⟩ := start
  have count : 2^E≤D.card := Nat.le_of_mul_le_mul_left (room.trans many) pos
  let a : Slot E → ℕ := fun i => (D.equivFin.symm (Fin.castLE count i)).val
  have mem (i : Slot E) : a i∈D := (D.equivFin.symm (Fin.castLE count i)).property
  have inj : Function.Injective a := by
    intro i k e
    have k₀ := D.equivFin.symm.injective (Subtype.ext e :
      D.equivFin.symm (Fin.castLE count i)=D.equivFin.symm (Fin.castLE count k))
    exact Fin.ext (congrArg (@Fin.val D.card) k₀)
  let b : Board E := {
    page := (family A).packet x
    valid := NativeSafety.uniformCompactDomain_own A x.val
    codes := fun i => c (a i)
    base := B.encode
    site := fun i => s (a i)
    row := fun i => r (a i)
    short := fun i => (fam.one _ (mem i)).2.1.1.2
    formed := fun i => (fam.one _ (mem i)).2.1.1.1
    single := fun i => (fam.one _ (mem i)).1
    sites := fun i k e => inj (fam.family.inj (mem i) (mem k) e)
    distinct := fun i k e => inj (fam.rows (mem i) (mem k) e)
    width := fun i => (fam.one _ (mem i)).2.1.2.1
    exactRow := fun i => (fam.one _ (mem i)).2.1.2.2 }
  refine ⟨b,⟨rfl,a,inj,fun i => fam.one _ (mem i)⟩,fee.2,⟨B,?_,rfl⟩,fun i =>
    (Shore.applies _ _ _).mpr ⟨b.valid,pass _ (mem i)⟩⟩
  have h := fee.1
  change B.WellFormed (Coast.Native.width (Shore.span A x.val)) at h
  rw [Shore.time_level] at h
  exact h

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.source
#print axioms CoastlineQ.Own.Cube.board
