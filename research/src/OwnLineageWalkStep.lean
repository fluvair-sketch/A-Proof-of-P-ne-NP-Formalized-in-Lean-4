import OwnLineageConflict

/-! A backwards move keeps a chosen physical cell in a false pair.
It follows the two old target slots unless they already describe the
true trace. In that case the new partner is a conflicting compulsory
read of this same KEEP row. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

structure Focus (P : Packet) where
  n : Node P
  a : Addr
  slot : Fin 2

variable {P : Packet} {S : Set Bits} {t h : ℕ} {x y : Focus P} {r : Row P}

def Focus.location (x : Focus P) := x.a x.slot
def Focus.letter (x : Focus P) := x.n.values x.slot
def Focus.follow (x : Focus P) (r : Row P) : Focus P := ⟨r.pre,x.a,x.slot⟩
def Focus.replace (x : Focus P) (r : Row P) (b : Bool) : Focus P :=
  ⟨r.mixed b x.slot,r.pair x.a b x.slot,0⟩

structure Valid (P : Packet) (S : Set Bits) (t h : ℕ) (x : Focus P) : Prop where
  time : t≤P.d
  fit : NativeFits P.w t x.n.ctrl x.a
  support : x.n.key t x.a∈layer P S h
  admitted : x.n.key t x.a∈S
  bad : ¬x.n.real t x.a

structure Hop (P : Packet) (S : Set Bits) (t h : ℕ) (x y : Focus P) (r : Row P) : Prop where
  keep : Kept P S t h x.a r
  output : r.post x.a=x.n
  route : (¬r.pre.real t x.a ∧ y=x.follow r) ∨
    ∃ f b, Conflict P S t h x.a r f b ∧ y=x.replace r b

namespace Hop

variable (e : Hop P S t h x y r)
include e

theorem old : y.location=x.location ∧ y.letter=r.old (.inl x.slot) := by
  rcases e.route with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩

theorem updated : x.letter=(r.put x.location).getD y.letter := by
  rw [e.old.2,Focus.letter,←e.output]
  exact r.update _ _

/-- The new pair is an actual ordered KEEP premise, with the
distinguished slot mapped back to its own old target slot. -/
theorem selector :
    ∃ f : Fin 2 → Tickets.Slot,
      StrictMono (fun i => rowIndex (f i)) ∧ f y.slot=.inl x.slot ∧
      Function.Injective y.a ∧ y.n.ctrl=r.ctrl ∧
      y.a=(fun i => extendAddr r.ctrl x.a (f i)) ∧
      y.n.values=(fun i => r.old (f i)) := by
  rcases e.route with ⟨_,rfl⟩|⟨_,b,k,rfl⟩
  · exact ⟨Sum.inl,fun _ _ h => h,rfl,(distinctB_correct _).mp e.keep.active.2.2.1,rfl,rfl,rfl⟩
  have order : rowIndex (Sum.inl x.slot : Tickets.Slot)<rowIndex (.inr b : Tickets.Slot) := by
    cases b
    · exact x.slot.isLt
    exact x.slot.isLt.trans (by decide : 2<3)
  refine ⟨Tickets.two (.inl x.slot) (.inr b),?_,rfl,?_,rfl,?_,?_⟩
  · intro i j lt
    fin_cases i <;> fin_cases j <;> first | exact order | exact False.elim (by revert lt;decide)
  · intro i j same
    fin_cases i <;> fin_cases j
    · rfl
    · exact (k.third x.slot same).elim
    · exact (k.third x.slot same.symm).elim
    rfl
  · funext i;fin_cases i <;> rfl
  · funext i;fin_cases i <;> rfl

theorem selected :
    ∃ u : Finset (Fin (2+2)), ∃ p : u∈omittedPairs 2,
      keepSelector u p y.slot=.inl x.slot ∧ distinctB y.a=true ∧
      y.n.ctrl=r.ctrl ∧ y.a=(fun i => extendAddr r.ctrl x.a (keepSelector u p i)) ∧
      y.n.values=(fun i => r.old (keepSelector u p i)) := by
  obtain ⟨f,l,slot,dist,m,a,v⟩ := e.selector
  obtain ⟨u,p,rfl⟩ := all_mono_selectors_covered f l
  exact ⟨u,p,slot,(distinctB_correct _).mpr dist,m,a,v⟩

theorem valid (base : closed P (view P S)) : Valid P S t h y := by
  obtain ⟨f,_,_,_,ctrl,addr,_⟩ := e.selector
  have fit : NativeFits P.w t y.n.ctrl y.a := by
    rw [ctrl,addr]
    have old := (Early.oldFits e.keep.dec).1
    exact ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,fun i => e.keep.addresses (f i)⟩
  have good : y.n.key t y.a∈layer P S h ∧ ¬y.n.real t y.a := by
    rcases e.route with ⟨bad,rfl⟩|⟨_,b,k,rfl⟩
    · exact ⟨e.keep.pair,bad⟩
    exact ⟨k.admitted x.slot,k.unreal x.slot⟩
  exact ⟨e.keep.active.1.le,fit,good.1,descend base _ good.1,good.2⟩

end Hop
end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.Hop.selected
#print axioms CoastlineQ.Own.Lineage.Hop.updated
#print axioms CoastlineQ.Own.Lineage.Hop.valid
