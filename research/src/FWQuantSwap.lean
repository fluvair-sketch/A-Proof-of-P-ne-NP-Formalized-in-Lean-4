import FWQuantDirection

/-! Arbitrary local decoders are permitted after the book is fixed.
    Conversely, every individual bad difference can be the unique
    obstruction on that very history. -/
namespace FinalWeave.QuantSwap
open PNP.Replay (Slot Book Run Accurate)
open Paid (Vec signal)
open Mask (mass)
open QuantIsolate (bad)
open QuantDirection (fit target visible cover)
open scoped Classical
noncomputable section
variable {E q : ℕ} {S U : Finset (Slot E)} {i j k : Slot E}
    {w : Book E}

def solves (w : Book E) (S U : Finset (Slot E)) (x y : Vec E) :=
  fit (signal w.first) S U x y ∧ fit (signal w.second) S U x y

theorem transfer (x y a b : Vec E) (eq : x-y=a-b) :
    solves w S U x y ↔ solves w S U a b := by
  have same {L : Type} [AddCommGroup L] (A : Vec E →+ L) :
      A x=A y ↔ A a=A b := by
    rw [←sub_eq_zero,←sub_eq_zero (a:=A a),←map_sub,eq,map_sub]
  have agreed (V : Finset (Slot E)) :
      StopParity.part V x=StopParity.part V y ↔ StopParity.part V a=StopParity.part V b := by
    rw [←sub_eq_zero,←sub_eq_zero (a:=StopParity.part V a),←QuantDirection.sub,eq,QuantDirection.sub]
  simp only [solves,QuantDirection.fit_iff,same,target,Prod.mk.injEq,agreed]

theorem all_local (w : Book E) (wide : 2≤E) :
    (∀ v, bad S U v → ∃ a b, MergeLimit.half a ∧ MergeLimit.half b ∧
      a-b=v ∧ solves w S U a b) ↔
    StopCross.both w S ∧ StopCross.both w U := by
  constructor
  · intro vary
    let R : Vec E → Vec E → Prop := fun x y => solves w S U x y
    have enough : cover R S U := by
      intro v hit
      obtain ⟨x,y,_,_,eq,h⟩ := vary v hit
      exact ⟨x,y,h,eq⟩
    exact QuantDirection.propagate enough ((QuantDirection.local_iff R).mpr (fun _ _ h => h))
  rintro ⟨s,u⟩ v hit
  obtain ⟨x,y,hx,hy,eq⟩ := MergeLimit.decompose wide v hit.1
  have a : Mask.label x=false := by simp [Mask.label,hx.1]
  have b : Mask.label y=false := by simp [Mask.label,hy.1]
  exact ⟨x,y,hx,hy,eq.symm,(QuantDirection.fit_iff _).mpr (fun l =>
    Prod.ext (s.1 x y a b l) (u.1 x y a b l)),
    (QuantDirection.fit_iff _).mpr (fun l =>
    Prod.ext (s.2 x y a b l) (u.2 x y a b l))⟩

theorem trap (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uk : k∉U)
    (wide : 2≤E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E) :
    ∃ v, bad S U v ∧ (∃ x y, MergeLimit.half x ∧ MergeLimit.half y ∧ x-y=v) ∧
      ∀ x y, x-y=v → ¬solves w S U x y := by
  have miss : ¬(StopCross.both w S ∧ StopCross.both w U) :=
    fun h => cheap.not_gt (StopCross.two_cuts i j k si sj (fun m => uk (inside m))
      (inside si) uj uk (by omega) bits ok h.1 h.2)
  rw [←all_local w wide] at miss
  push Not at miss
  obtain ⟨v,badV,fail⟩ := miss
  obtain ⟨a,b,ha,hb,eq⟩ := MergeLimit.decompose wide v badV.1
  exact ⟨v,badV,⟨a,b,ha,hb,eq.symm⟩,fun x y same work =>
    fail a b ha hb eq.symm ((transfer x y a b (same.trans eq)).mp work)⟩

/-- Compare the order "choose an affordable book, then compare"
    with a book that may be replaced for every two prescribed tests. -/
theorem can_move (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S)
    (uj : j∈U) (uk : k∉U) (a b c d : Vec E)
    (ha : mass a=0) (hb : mass b=0) (hc : mass c=0) (hd : mass d=0) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      solves w S U a b ∧ solves w S U c d := by
  let x := Mask.pin i + Mask.pin j
  let y := Mask.pin j + Mask.pin k
  let z := Mask.pin i + Mask.pin k
  have sk : k∉S := fun m => uk (inside m)
  have ui := inside si
  have hx : bad S U x := by
    refine ⟨?_,.inl ?_⟩
    · simpa [Mask.label,x] using StopParity.pair_even i j
    simp [x,StopParity.cmp,SquareMask.bit_eq,si,sj,Mask.bit]
  have hy : bad S U y := by
    refine ⟨?_,.inr ?_⟩
    · simpa [Mask.label,y] using StopParity.pair_even j k
    simp [y,StopParity.cmp,SquareMask.bit_eq,uj,uk,Mask.bit]
  have hz : bad S U z := by
    refine ⟨?_,.inl ?_⟩
    · simpa [Mask.label,z] using StopParity.pair_even i k
    simp [z,StopParity.cmp,SquareMask.bit_eq,si,sk,Mask.bit]
  have diff : target S U x≠target S U y ∧ target S U x≠target S U z ∧
      target S U y≠target S U z := by
    simp [x,y,z,target,StopParity.cmp,SquareMask.bit_eq,si,sj,sk,ui,uj,uk,Mask.bit]
  have room : ∃ v, bad S U v ∧ a-b≠v ∧ c-d≠v := by
    by_contra! h
    have alt (v) (fresh : bad S U v) : a-b=v ∨ c-d=v :=
      or_iff_not_imp_left.mpr (h v fresh)
    have xy : x≠y := fun e => diff.1 (congrArg _ e)
    have xz : x≠z := fun e => diff.2.1 (congrArg _ e)
    have yz : y≠z := fun e => diff.2.2 (congrArg _ e)
    rcases alt x hx with h1|h1 <;> rcases alt y hy with h2|h2 <;>
      rcases alt z hz with h3|h3 <;> first
        | exact xy (h1.symm.trans h2)
        | exact xz (h1.symm.trans h3)
        | exact yz (h2.symm.trans h3)
  obtain ⟨v,hv,first,second⟩ := room
  obtain ⟨B,same,fee,does⟩ := QuantDirection.escape r inside si sj uj v hv
  exact ⟨B,same,fee,(does a b ha hb).mpr first,(does c d hc hd).mpr second⟩

end
end FinalWeave.QuantSwap
#print axioms FinalWeave.QuantSwap.transfer
#print axioms FinalWeave.QuantSwap.all_local
#print axioms FinalWeave.QuantSwap.trap
#print axioms FinalWeave.QuantSwap.can_move
