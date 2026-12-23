import FWStopParity

/-! Distinguish a test of a single candidate from a decision of Q.
    Exhibit the exact equal-price book for a nontrivial cut and the
    obstruction to doing two independent cuts on that same book. -/
namespace FinalWeave.StopCross
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open Paid (signal Vec)
open Mask (label pin)
open StopParity (part)
open scoped Classical
noncomputable section
variable {j E n u q : ℕ} {p : Bits} {R : Bits → Bits} {s : Supply}

def all_twist (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (R : Bits → Bits) :=
  ∀ c : Bits, c.length≤p.length^3 → Press.twist P (R (Complexity.pair p c)) f e

theorem no_iff (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f) :
    p∉Shore.Q ↔ all_twist P f e R := by
  rw [Press.whole_page P f e src valid inj]
  simp only [all_twist,not_exists,not_and,not_not]

theorem halts (A : TM j) {time : ℕ → ℕ} (dec : A.DecidesInTime Shore.Q time)
    (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (inj : Function.Injective f) :
    ∃ c t, t≤time p.length ∧ A.reachesIn t (A.initCfg p) c ∧ A.halted c ∧
      (c.output.cells 1=Γ.zero ↔ all_twist P f e R) ∧
      (c.output.cells 1=Γ.one ↔
        ∃ w : Bits, w.length≤p.length^3 ∧ ¬Press.twist P (R (Complexity.pair p w)) f e) := by
  obtain ⟨c,t,lim,path,halt,pos,neg⟩ := dec p
  refine ⟨c,t,lim,path,halt,?_,?_⟩
  · rw [←no_iff P f e src valid inj]
    refine ⟨fun z ok => ?_,neg⟩
    exact (by decide : Γ.zero ≠ Γ.one) (z.symm.trans (pos ok))
  rw [←Press.whole_page P f e src valid inj]
  refine ⟨fun z => Classical.byContradiction fun no => ?_,pos⟩
  exact (by decide : Γ.zero ≠ Γ.one) ((neg no).symm.trans z)

def both (w : Book E) (S : Finset (Slot E)) :=
  Angle.Resolves label (signal w.first) (part S) ∧
  Angle.Resolves label (signal w.second) (part S)

theorem closed_conflict {L D : Type} [AddCommGroup L] [AddCommGroup D]
    (A : Vec E →+ L) (B : Vec E →+ D) (f : Vec E → Mask.F)
    (readA : Angle.Resolves label A f) (readB : Angle.Resolves label B f)
    {x y : Vec E} (hx : label x=false) (hy : label y=false)
    (diff : f x≠f y) :
    ¬∃ z, label z=false ∧ A z=A x ∧ B z=B y := by
  rintro ⟨z,hz,l,r⟩
  exact diff ((readA z x hz hx l).symm.trans (readB z y hz hy r))

/-- If both sides recover two genuine nested cut parities after
    aggregation, the original exact threshold cannot be maintained. -/
theorem two_cuts {w : Book E} {S U : Finset (Slot E)}
    (i j k : Slot E) (si : i∈S) (sj : j∉S) (sk : k∉S)
    (ui : i∈U) (uj : j∈U) (uk : k∉U)
    (wide : 0<E) (bits : 4*E≤q) (ok : Accurate w q)
    (one : both w S) (two : both w U) :
    q*2^E < w.total q := by
  by_contra! low
  have eq := le_antisymm low (PNP.Replay.total_lower w wide bits ok)
  let f := fun v => (part S v,part U v)
  have left : Angle.Resolves label (signal w.first) f :=
    fun x y a b l => Prod.ext (one.1 x y a b l) (two.1 x y a b l)
  have right : Angle.Resolves label (signal w.second) f :=
    fun x y a b l => Prod.ext (one.2 x y a b l) (two.2 x y a b l)
  have test := Angle.two_values _ _ label Mask.mass_law
    (Paid.book_cross w wide bits ok eq) f left right
    (pin i+pin j) (pin j+pin k) (pin k+pin k)
    (StopParity.pair_even ..) (StopParity.pair_even ..) (StopParity.pair_even ..)
  simp [f,StopParity.cmp,SquareMask.bit_eq,Mask.bit,si,sj,sk,ui,uj,uk] at test

def meets (w : Joint s u) (S : Finset (Slot (3*u))) :=
  (∀ k, w.precise k ∧ w.first.price k=k*S.card ∧
    w.second.price k=k*Sᶜ.card ∧ w.charge k=k*2^(3*u)) ∧
  Angle.Cross (signal w.first) (signal w.second) ∧ both w.toBook S

theorem one_cut (s : Supply) (r : Run (3*u)) (pos : 0<u)
    (S : Finset (Slot (3*u))) :
    meets (Allocate.allocate s r Sᶜ) S := by
  have bill := Allocate.invoice s r Sᶜ
  obtain ⟨ok,pay,_,_⟩ := bill (4*(3*u))
  refine ⟨fun k => ?_,Paid.joint_cross _ pos le_rfl ok pay.le,StopParity.shared s r S⟩
  obtain ⟨right,fee,first,second⟩ := bill k
  rw [compl_compl] at first
  exact ⟨right,first,second,fee⟩

end
end FinalWeave.StopCross
#print axioms FinalWeave.StopCross.no_iff
#print axioms FinalWeave.StopCross.halts
#print axioms FinalWeave.StopCross.closed_conflict
#print axioms FinalWeave.StopCross.two_cuts
#print axioms FinalWeave.StopCross.one_cut
