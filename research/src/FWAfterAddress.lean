import FWAfterHalf
import FWAfterScale
import FWAfterTurn

/-! The accounting maps are selected first. Every native row name
    is then written literally on a common set of coordinates, before
    the changing candidate or the sacrificed row has been selected. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open Feedback.Native (take word raw)
open StopParity (part)
variable {L : ℕ} {a : Slot E} {U : Finset (Slot E)} {w : Book E}

structure Address (L : ℕ) (w : Book E) (a : Slot E) (U : Finset (Slot E)) where
  site : Fin L ↪ Slot E
  code : Bits → Vec E
  literal : ∀ r k, code r (site k)=Mask.bit (take L r k)
  small : ∀ r, MergeLimit.half (code r)
  fixed : ∀ r j, code r a=code j a ∧ part U (code r)=part U (code j)
  side : (∀ r j, signal w.first (code r)=signal w.first (code j)) ∨
         (∀ r j, signal w.second (code r)=signal w.second (code j))

private def bits (x : Vec E) : Input (2^E) := fun i => decide (x i≠0)
private def vector (v : Input (2^E)) : Vec E := fun i => Mask.bit (v i)

private theorem back (x : Vec E) : vector (bits x)=x := by
  funext i
  exact (by decide : ∀ a : ZMod 2, Mask.bit (decide (a≠0))=a) (x i)

theorem encode (w : Book E) (a : Slot E) (U : Finset (Slot E)) (pos : 0<E)
    (prec : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E)
    (space : 2*((2^E+1)^L)<2^(2^E/2-3)) :
    Nonempty (Address L w a U) := by
  obtain ⟨S,big,cap,fixed,side⟩ := AfterFibre.half w a U pos prec ok cheap
  have inj : Function.Injective (@bits E) := Function.LeftInverse.injective back
  have room : (2^E+1)^L<(S.image bits).card := by
    rw [Finset.card_image_of_injective _ inj]
    exact Nat.lt_of_mul_lt_mul_left (space.trans_le big)
  obtain ⟨site,pack,mem,read⟩ := WeftShatter.rich _ room
  let code (r : Bits) : Vec E := vector (pack (take L r))
  have member (r) : code r∈S := by
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (mem (take L r))
    unfold code
    rw [←eq,back]
    exact hx
  refine ⟨⟨site,code,fun r k => ?_,fun r => cap _ (member r),
    fun r j => fixed _ (member r) _ (member j),?_⟩⟩
  · exact congrArg Mask.bit (read _ k)
  exact side.imp (fun h r j => h _ (member r) _ (member j))
    (fun h r j => h _ (member r) _ (member j))

variable (b : Address L w a U)

theorem Address.hit (r j : Bits) : Weft.collision w (b.code r) (b.code j) :=
  b.side.imp (fun h => h r j) (fun h => h r j)

theorem Address.separate (hr : r.length=L) (hj : j.length=L)
    (diff : r≠j) : ∃ k, Loop.silentAt w a (b.code r) (b.code j) (b.site k) := by
  have ne : take L r ≠ take L j := by
    intro eq
    exact diff ((raw hr).symm.trans ((congrArg word eq).trans (raw hj)))
  obtain ⟨k,bit⟩ := Function.ne_iff.mp ne
  refine ⟨k,Loop.make (b.small r).1 (b.small j).1 (b.hit r j) (b.fixed _ _).1 ?_⟩
  rw [b.literal,b.literal]
  exact fun eq => bit ((by decide : ∀ l h : Bool, Mask.bit l=Mask.bit h → l=h) _ _ eq)

theorem Address.native {s : Supply} {m : Cube.Machines} {P : Pairs p n}
    (panel : Weft.Panel s m P z E) (r : Bits) (k : Fin L) :
    Weft.probeBit panel (b.site k) (b.code r)=take L r k := by
  apply (by decide : ∀ l h : Bool, Mask.bit l=Mask.bit h → l=h)
  exact (panel.probe _ _).trans (b.literal r k)

theorem Address.gate {g : Bits → Bits} {gates : Three.Gate}
    (built : ∀ v, BarrierRoundTrip.Thread.Built v (g v))
    (cheap : Three.ExactGate g gates) (r : Bits) (k : Fin L) :
    let f := Mask.enumeration E
    Mask.value f gates (f.symm (b.site k)) (f.symm a) (b.code r) =
      Mask.bit (take L r k) + b.code r a := by
  intro f
  have yes (i : Input E) : Mask.kept gates i=1 := by
    have h : Angle.refuse gates i i ≠ true := fun bad =>
      ((cheap.2 _).2 : Angle.charge g gates i<3).not_ge (Angle.gap built i bad)
    rw [Mask.kept,Bool.eq_false_iff.mpr h]
    rfl
  rw [Mask.exact_value built (fun i => (cheap.2 i).1),yes,yes,one_mul,one_mul,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,b.literal]

end
end FinalWeave.After
#print axioms FinalWeave.After.encode
#print axioms FinalWeave.After.Address.separate
#print axioms FinalWeave.After.Address.native
#print axioms FinalWeave.After.Address.gate
