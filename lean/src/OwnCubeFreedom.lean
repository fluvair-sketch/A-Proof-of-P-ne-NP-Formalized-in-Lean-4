import OwnCubeLength

/-! Reverse inclusion is the exact dual of the cost order for
the K15 word on this page. The same statement fails when the
observations remember the identity of every failed row. -/
namespace CoastlineQ.Own.Cube.Level
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Saturation hiding W
open Drop (Contract folded on_bad)
open Quant
open Context
open scoped Classical
noncomputable section

variable {ι : Type} {k l t : ℕ} {A : TM k} {P : Packet}
    {q : Polynomial ℕ} {C D : RawCircuit} {f : Rule ι} {w r : Bits}

def Pool (p : Bits) (P : Packet) :=
  {B : RawCircuit | B.WellFormed (width P.w) ∧ B.encode.length≤p.length^3}

def coarse (p : Bits) (q : Polynomial ℕ) (P : Packet) (f : Rule ι) (D : RawCircuit) :=
  {B : RawCircuit | B∈Pool p P ∧ Drop.output (folded q p B.encode)=
    Drop.output (Context.table P (diagonal P f D))}

def detailed (p : Bits) (P : Packet) (f : Rule ι) (D : RawCircuit) :=
  {B : RawCircuit | B∈Pool p P ∧
    ∀ z, demand p B.encode z ↔ Pinned.GoodAt P (diagonal P f D) z}

theorem member_iff (own : Shore.real A l) (contract : Contract q) :
    let p := Shore.page A l
    let P := Select.packet A l
    C∈coarse p q P f D ↔ C∈Pool p P ∧ ¬Passes P f D := by
  intro p P
  constructor
  · rintro ⟨ok,eq⟩
    refine ⟨ok,fun full => ?_⟩
    have on : Context.table P (diagonal P f D)=Drop.normal false :=
      congrArg Drop.normal (decide_eq_false (not_not.mpr full))
    rw [on,Drop.words.1,on_bad contract (Shore.no own) ok.2] at eq
    exact Drop.nonunit eq
  rintro ⟨ok,miss⟩
  have off : Context.table P (diagonal P f D)=Drop.normal true :=
    congrArg Drop.normal (decide_eq_true miss)
  exact ⟨ok,by rw [off,on_bad contract (Shore.no own) ok.2]⟩

theorem alternatives (own : Shore.real A l) (contract : Contract q) (f : Rule ι) (D : RawCircuit) :
    let p := Shore.page A l
    let P := Select.packet A l
    coarse p q P f D=if Passes P f D then ∅ else Pool p P := by
  intro p P
  ext C
  refine (member_iff (C:=C) (D:=D) (f:=f) own contract).trans ?_
  split
  · next h => exact iff_of_false (fun u => u.2 h) id
  next h => exact and_iff_left h

theorem gap (own : Shore.real A l) (best : Crossing.shortest (Shore.page A l) w) :
    (Shore.page A l).length^3<w.length := by
  by_contra! cheap
  exact Shore.no own ((Shore.original _).mpr ⟨best.1.1,w,cheap,best.1.2⟩)

private theorem flip_order (U : Set RawCircuit) (u : U.Nonempty) (L : ℕ) (gt : 7<L)
    (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then L else 7) ≤ (if q then L else 7)) ↔
      (if q then (∅ : Set RawCircuit) else U) ⊆ (if p then ∅ else U) := by
  have notEmpty : ¬U⊆(∅ : Set RawCircuit) := by
    obtain ⟨x,m⟩ := u; exact fun sub => sub m
  by_cases a : p <;> by_cases b : q <;> simp [a,b,gt.le,gt.not_ge,notEmpty]

theorem dual (own : Shore.real A l) (large : 7≤(Shore.page A l).length^3)
    (contract : Contract q) (best : Crossing.shortest (Shore.page A l) w)
    (f : Rule ι) (C D : RawCircuit) :
    let p := Shore.page A l
    let P := Select.packet A l
    (amount P w.length f C≤amount P w.length f D) ↔
      coarse p q P f D ⊆ coarse p q P f C := by
  intro p P
  have inhabited : (Pool p P).Nonempty :=
    ⟨Byte.tiny false,(Byte.formed _ _).1,(Byte.size _).trans_le large⟩
  rw [alternatives own contract,alternatives own contract,amount,amount]
  exact flip_order _ inhabited _ (large.trans_lt (gap own best)) _ _

theorem distinguish {p : Bits} {r s : Bits}
    (c : SameRows p P f C) (d : SameRows p P f D)
    (v : p∈Shore.dom) (a : Fault p C.encode r) (b : Fault p D.encode s) (ne : r≠s) :
    ∀ B, B∈detailed p P f C → B∉detailed p P f D := by
  intro B u g
  have left := (u.2 r).trans (c r).symm
  have right := (g.2 r).trans (d r).symm
  exact ((a.2.2 r a.2.1).mpr rfl) (left.mp (right.mpr ((b.pass v r).mpr ne)))

def choose (i : ι) : Rule ι := fun _ x => x i

theorem witness (i : ι) (n : ℕ) (P : Packet) : Reliable P n (choose i) :=
  fun _ _ _ all => all i

theorem concrete (own : Shore.real A l) (contract : Contract q)
    (a : Fault (Shore.page A l) C.encode r) {s : Bits}
    (b : Fault (Shore.page A l) D.encode s) (ne : r≠s)
    (left : C.WellFormed (width (Select.packet A l).w))
    (right : D.WellFormed (width (Select.packet A l).w)) (i : ι) :
    let p := Shore.page A l
    let P := Select.packet A l
    let g := choose i
    Reliable P p.length g ∧ coarse p q P g C=Pool p P ∧ coarse p q P g D=Pool p P ∧
    C∈detailed p P g C ∧ D∈detailed p P g D ∧
    (∀ B, B∈detailed p P g C → B∉detailed p P g D) ∧
    ¬detailed p P g D⊆detailed p P g C := by
  intro p P g
  have v : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  have law : Reliable P p.length g := witness i _ _
  have low (B : RawCircuit) : SameRows p P g B := fun z => Block.worker A l B z
  have c := (unaltered law a left).mp (low C)
  have d := (unaltered law b right).mp (low D)
  have rgt : D∈detailed p P g D := ⟨⟨right,b.1⟩,low D⟩
  have apart := distinguish (low C) (low D) v a b ne
  refine ⟨law,?_,?_,⟨⟨left,a.1⟩,low C⟩,rgt,apart,fun sub => apart _ (sub rgt) rgt⟩
  · rw [alternatives own contract,ite_eq_right c]
  rw [alternatives own contract,ite_eq_right d]

end
end CoastlineQ.Own.Cube.Level
#print axioms CoastlineQ.Own.Cube.Level.dual
#print axioms CoastlineQ.Own.Cube.Level.concrete
