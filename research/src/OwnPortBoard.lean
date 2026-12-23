import OwnNeedleJoin
import OwnNeedleTime
import OwnNeedleExact
import OwnSource
import OwnPortFactor

/-! Read the integer diagonal from actual failures of the old
verifier. Indices refer to complete circuit codes on the same
page. They are fixed before the choice of any searcher. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open PNP.Replay
open PNP.Weaving (Supply)
open Needle (Bits)
open scoped Classical
noncomputable section

structure Board (E : ℕ) where
  page : Bits
  valid : page∈Shore.dom
  codes : Slot E → RawCircuit
  base : Bits
  site : Slot E → ℕ
  row : Slot E → Bits
  short : ∀ i, (codes i).encode.length≤page.length^3
  formed : ∀ i, (codes i).WellFormed (Coast.Native.width (2*page.length+3))
  single : ∀ i, Needle.Flip (codes i).encode base (site i)
  sites : Function.Injective site
  distinct : Function.Injective row
  width : ∀ i, (row i).length=Shore.width page
  exactRow : ∀ i r, Shore.rawTest page (codes i).encode r≠[true] ↔ r=row i

variable {j n E K : ℕ} (A : TM j) (x : Qualified A)

def Origin (b : Board E) :=
  b.page=(family A).packet x ∧ ∃ a : Slot E → ℕ, Function.Injective a ∧
    ∀ i, Needle.Single A x (a i) b.base (b.site i) (b.codes i) (b.row i)

theorem choose (h : Needle.Wall A x K) (active : 0<K) (room : K*2^E≤(length A x)^3) :
    ∃ b : Board E, Origin A x b := by
  obtain ⟨D,z,s,c,r,_,many,fam,_⟩ := h
  have count : 2^E≤D.card := Nat.le_of_mul_le_mul_left (room.trans many) active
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
    base := z
    site := fun i => s (a i)
    row := fun i => r (a i)
    short := fun i => (fam.one _ (mem i)).2.1.1.2
    formed := fun i => (fam.one _ (mem i)).2.1.1.1
    single := fun i => (fam.one _ (mem i)).1
    sites := fun i k e => inj (fam.family.inj (mem i) (mem k) e)
    distinct := fun i k e => inj (fam.rows (mem i) (mem k) e)
    width := fun i => (fam.one _ (mem i)).2.1.2.1
    exactRow := fun i => (fam.one _ (mem i)).2.1.2.2 }
  exact ⟨b,rfl,a,inj,fun i => fam.one _ (mem i)⟩

namespace Board
variable (b : Board E)

def failure : Square E :=
  Matrix.of fun i k => if Shore.rawTest b.page (b.codes i).encode (b.row k)≠[true] then 1 else 0

theorem identity : b.failure=1 := by
  ext i k
  simp only [failure,Matrix.of_apply,b.exactRow,b.distinct.eq_iff,Matrix.one_apply]
  by_cases e : i=k
  · subst k;rfl
  rw [ite_eq_right (Ne.symm e),ite_eq_right e]

theorem kernel (b : Board (3*n)) (s : Supply) :
    b.failure=PNP.KernelTensor.matrix s.middle n :=
  b.identity.trans (PNP.KernelTensor.matrix_eq s.legal n).symm

theorem forced {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (i : Slot E) : F (pair b.page (b.codes i).encode)=b.row i := by
  have bad : ¬Coast.Good Shore.body Shore.width b.page (b.codes i).encode := fun g =>
    (b.exactRow i _).mpr rfl ((Shore.applies _ _ _).mp (g _ (b.width i))).2
  have missed := (audit _ b.valid _).mp bad
  exact (b.exactRow i _).mp (fun ok => missed.2 ((Shore.applies _ _ _).mpr ⟨b.valid,ok⟩))

theorem extension {F : Bits → Bits} (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (i : Slot E) (miss : F (pair b.page (b.codes i).encode)≠b.row i) :
    Coast.Eligible Shore.dom Shore.body Shore.width b.page (b.codes i).encode := by
  refine ⟨b.valid,b.short i,?_⟩
  by_contra fail
  have no := (audit _ b.valid _).mp fail
  exact miss ((b.exactRow i _).mp (fun ok => no.2 ((Shore.applies _ _ _).mpr ⟨b.valid,ok⟩)))

end Board
end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.choose
#print axioms CoastlineQ.Own.Port.Board.kernel
#print axioms CoastlineQ.Own.Port.Board.forced
