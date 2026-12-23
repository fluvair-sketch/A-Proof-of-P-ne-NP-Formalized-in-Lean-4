import FWLoopPrice

/-! A genuine gate corner after freezing the first released bit.  The
    auxiliary record may be any function of the mask, including a trace
    of adaptive questions, so long as it is shared across gate requests. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
variable {g : Bits → Bits} {d : Three.Gate} {w : Book E} {b : ℕ}

def silentAt (w : Book E) (a : Slot E) (x y : Vec E) (i : Slot E) :=
  Weft.collision w x y ∧ x a=y a ∧ x i≠y i ∧
  Mask.Corner w Three.tag0 (Mask.enumeration E) ((Mask.enumeration E).symm i)
    ((Mask.enumeration E).symm a) (x-y)

theorem make {a i : Slot E} {x y : Vec E} (hx : Mask.mass x=0) (hy : Mask.mass y=0)
    (same : Weft.collision w x y) (anchor : x a=y a) (ne : x i≠y i) :
    silentAt w a x y i := by
  have blind : Mask.blind w (x-y) := by
    unfold Mask.blind
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero]
    exact same
  have on : (x-y) i=1 := (by decide : ∀ r s : ZMod 2, r≠s → r-s=1) _ _ ne
  exact ⟨same,anchor,ne,rfl,QuantDirection.zero hx hy,blind,
    by rw [Equiv.apply_symm_apply,on],by rw [Equiv.apply_symm_apply,Pi.sub_apply,anchor,sub_self]⟩

theorem arbitrary (a : Slot E) (aux : Vec E → Input b)
    (few : 2*(b+2)<2^E) (wide : 0<E) (bits : 4*E≤q) (ok : Accurate w q)
    (cheap : w.total q≤q*2^E) :
    ∃ x y i, Mask.mass x=0 ∧ Mask.mass y=0 ∧ aux x=aux y ∧ silentAt w a x y i := by
  let first : Vec E → Input 1 := fun x _ => decide (x a≠0)
  have cross := Paid.book_cross w wide bits ok
    (le_antisymm cheap (PNP.Replay.total_lower w wide bits ok))
  by_contra none
  have law (x y : Vec E) (hx : Mask.mass x=0) (hy : Mask.mass y=0)
      (col : Weft.collision w x y) (eq : aux x=aux y) (hit : first x=first y) : x=y := by
    have anchor : x a=y a :=
      (by decide : ∀ r s : ZMod 2, decide (r≠0)=decide (s≠0) → r=s) _ _ (congrFun hit 0)
    funext i
    by_contra ne
    exact none ⟨x,y,i,hx,hy,eq,make hx hy col anchor ne⟩
  have size := LoopCount.bits _ _ cross aux first
    (fun x y hx hy l => law x y hx hy (.inl l)) (fun x y hx hy r => law x y hx hy (.inr r))
  omega

theorem half (a : Slot E) (wide : 3≤E) (bits : 4*E≤q) (ok : Accurate w q)
    (cheap : w.total q≤q*2^E) :
    ∃ x y i, MergeLimit.half x ∧ MergeLimit.half y ∧ silentAt w a x y i := by
  have big : 8≤(2:ℕ)^E := Nat.pow_le_pow_right (by decide : 0<2) wide
  obtain ⟨l,r,i,hl,hr,_,_,same,ne,corner⟩ :=
    arbitrary (b:=0) a (fun _ _ => false) (by omega) (by omega) bits ok cheap
  obtain ⟨x,y,hx,hy,eq⟩ := MergeLimit.decompose (by omega) (l-r) (QuantDirection.zero hl hr)
  have col := corner.2.2.1
  unfold Mask.blind at col
  rw [eq,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at col
  have rel (k) : l k=r k ↔ x k=y k := by
    rw [←sub_eq_zero,←sub_eq_zero (a:=x k)]
    exact (congrArg (fun v : ZMod 2 => v=0) (congrFun eq k)).to_iff
  exact ⟨x,y,i,hx,hy,make hx.1 hy.1 col ((rel _).mp same) (mt (rel _).mpr ne)⟩

def marked (d : Three.Gate) (a i : Slot E) (x y : Vec E) :=
  let e := Mask.enumeration E
  Mask.value e d (e.symm i) (e.symm a) (x-y)=1 ∧
    Mask.value e d (e.symm i) (e.symm a) x ≠ Mask.value e d (e.symm i) (e.symm a) y

theorem activated {a i : Slot E} {x y : Vec E} (test : silentAt w a x y i)
    (built : ∀ v, Thread.Built v (g v)) (reliable : ∀ v, Plain.sound v (g v) (d v))
    (low : Angle.charge g d ((Mask.enumeration E).symm i)<3) :
    marked d a i x y := by
  have one := (Mask.diagnostic test.2.2.2 built reliable).2.2.2 low
  refine ⟨one,fun eq => ?_⟩
  rw [map_sub,eq,sub_self] at one
  exact zero_ne_one one

theorem withHistory (a : Slot E) (wide : 0<E) (bits : 4*E≤q) (ok : Accurate w q)
    (cheap : w.total q≤q*2^E) (B : Vec E → Finset Bits)
    (legal : ∀ x, ask p A T (B x)) (aux : Vec E → Input b)
    (small : (peaks p A T).card * 2^(b+1)<need E) :
    ∃ x y i c, Mask.mass x=0 ∧ Mask.mass y=0 ∧ aux x=aux y ∧
      fits p A (B x) c ∧ fits p A (B y) c ∧ silentAt w a x y i := by
  let info : Vec E → Input b × ZMod 2 := fun x => (aux x,x a)
  have size : (peaks p A T).card * Fintype.card (Input b × ZMod 2)<need E := by
    simpa [Input,Fintype.card_prod,ZMod.card,pow_succ] using small
  obtain ⟨x,y,hx,hy,col,eq,c,l,r,ne⟩ := lose wide bits ok cheap legal info size
  obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
  exact ⟨x,y,i,c,hx,hy,congrArg Prod.fst eq,l,r,make hx hy col (congrArg Prod.snd eq) diff⟩

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.arbitrary
#print axioms FinalWeave.Loop.half
#print axioms FinalWeave.Loop.activated
#print axioms FinalWeave.Loop.withHistory
