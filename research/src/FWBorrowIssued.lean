import FWBorrow

/-! Classify the old code together with the new code actually issued by
    the installed solver. The latter is not assumed to equal board.base. -/
namespace FinalWeave.Borrow
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault)
open CoastlineQ.Own.Cube.OriginCut
open Cube.Pinned (GoodAt)
open Saturation hiding W
open ShoreGuard
open Backward (view)
open NativeJoin (prior Old)
open PNP.Weaving (Supply)
open scoped Classical
noncomputable section
variable {j l t : ℕ} {A : TM j} {C D : RawCircuit} {x y c : Bits} {P : Packet}

def together (P : Packet) (C D : RawCircuit) := view P (output C D Bool.or)

theorem reads_or (P : Packet) (C D : RawCircuit) (i : ℕ) (m : Meta P.D.toTM.Q)
    (a : Addr) (v : Ink) :
    together P C D i m a v = (inv P C i m a v || inv P D i m a v) := by
  apply Bool.eq_iff_iff.mpr
  exact Backward.see P (output C D Bool.or) i m a v

def mixed (P : Packet) (C D : RawCircuit) (r : Bits) :=
  ∃ (i : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (v : Old),
    decodeTrialBits (k:=2) P.w P.state r=some (.closure i m a v) ∧
    Staged.active P i m a v ∧ prior (inv P C) i m a v=false ∧
    prior (inv P D) i m a v=false ∧ prior (together P C D) i m a v=true ∧
    together P C D (i+1) (Staged.after P m v) a (Staged.contents P m a v)=false

theorem new_failure {r : Bits} (left : GoodAt P (inv P C) r)
    (right : GoodAt P (inv P D) r) :
    ¬GoodAt P (together P C D) r ↔ mixed P C D r := by
  constructor
  · intro bad
    unfold GoodAt testTrialBits at left right bad
    cases dec : decodeTrialBits (k:=2) P.w P.state r with
    | none => rw [dec] at bad;exact (bad rfl).elim
    | some step =>
      rw [dec] at left right bad
      cases step with
      | initial a =>
        exfalso
        apply bad
        simp only [testTrial] at left ⊢
        split
        · rename_i h
          rw [ite_eq_left h] at left
          rw [reads_or,left];rfl
        rfl
      | forbid i m a v =>
        exfalso
        apply bad
        simp only [testTrial] at left right ⊢
        split
        · rename_i h
          rw [ite_eq_left h,Bool.not_eq_true'] at left right
          rw [reads_or,left,right];rfl
        rfl
      | closure i m a v =>
        rw [Stop.transition] at left right bad
        push Not at bad
        obtain ⟨live,hit,off⟩ := bad
        refine ⟨i,m,a,v,dec,live,?_,?_,hit,Bool.eq_false_iff.mpr off⟩
        · apply Bool.eq_false_iff.mpr
          intro prev
          exact off (by rw [reads_or,left live prev];rfl)
        apply Bool.eq_false_iff.mpr
        intro prev
        exact off (by rw [reads_or,right live prev];simp)
  rintro ⟨i,m,a,v,dec,live,_,_,hit,off⟩ ok
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition] at ok
  exact Bool.false_ne_true (off.symm.trans (ok live hit))

def test (P : Packet) (C D : RawCircuit) (x y : Bits) :=
  GoodAt P (together P C D) x ∧ GoodAt P (together P C D) y ∧
    ∀ r∈rows P, r≠x → r≠y → ¬mixed P C D r

theorem coverage (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y) :
    let P := Select.packet A l
    ∀ f : Decoder, baseSafe P (output C D f) ↔ f=Bool.or ∧ test P C D x y := by
  intro P f
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  have outside (r : Bits) (a : r≠x) (b : r≠y) : ¬GoodAt P (together P C D) r ↔ mixed P C D r :=
    new_failure ((Cube.Block.worker A l C r).mp ((one.pass valid _).mpr a))
      ((Cube.Block.worker A l D r).mp ((other.pass valid _).mpr b))
  constructor
  · intro ok
    have eq := only_or real one other ok
    subst f
    have all := (check_rows P _).mpr ok
    exact ⟨rfl,all x (one.2.1.trans (Shore.packet_length A l)),
      all y (other.2.1.trans (Shore.packet_length A l)),
      fun r m a b h => (outside r a b).mpr h (all r m)⟩
  rintro ⟨rfl,first,second,rest⟩
  apply (check_rows P _).mp
  intro r m
  by_cases a : r=x
  · exact a.symm ▸ first
  by_cases b : r=y
  · exact b.symm ▸ second
  exact Classical.byContradiction (fun bad => rest r m a b ((outside r a b).mp bad))

theorem price (own : Shore.real A l) (real : Bare.RealAt A l t x)
    (one : Fault (Shore.page A l) C.encode x) (other : Fault (Shore.page A l) D.encode y)
    (passes : test (Select.packet A l) C D x y) (G : RawCircuit)
    (implements : let P := Select.packet A l
      ∀ w : Bits, w.length=width P.w →
        Binary.observe G w=(Binary.observe C w || Binary.observe D w)) :
    (Shore.page A l).length^3 < G.encode.length := by
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  have safe := (coverage real one other Bool.or).mpr ⟨rfl,passes⟩
  have eq := ShoreGuard.reads (Select.packet A l) G (output C D Bool.or)
    (fun w h => (congrArg (fun b => b=true) (implements w h)).to_iff)
  apply lt_of_not_ge
  intro low
  apply Shore.no own
  refine (Shore.original _).mpr ⟨valid,G.encode,low,fun r size => ?_⟩
  apply (Cube.Block.worker A l G r).mpr
  rw [eq]
  exact (check_rows _ _).mpr safe r (size.trans (Shore.packet_length A l))

theorem typed_fault (own : Shore.real A l) (big : 131072≤(Shore.page A l).length)
    (single : Fault (Shore.page A l) c y) :
    ∃ D : RawCircuit, c=D.encode ∧ D.WellFormed (width (Select.packet A l).w) := by
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  obtain ⟨T,core⟩ := Cube.core_exists valid (Shore.no own)
  obtain ⟨B,only⟩ := Head.real_test own big
  obtain ⟨r,⟨_,key⟩,_⟩ := Head.unique (C:=B) only core
  have absent := Cube.init_outside valid (Shore.no own) (Head.spelling key).1
  have ne : r≠y := fun h => absent (h.symm ▸ Cube.member.mpr (Cube.compulsory single))
  exact Cube.Pinned.wellformed A key ((single.pass valid r).mpr ne)

set_option maxHeartbeats 2200000 in
theorem installed (s : Supply) :
    ∃ (m : Cube.Machines) (l t : ℕ) (x y : Bits) (C D : RawCircuit),
      let p := Shore.page m.A l
      let P := Select.packet m.A l
      Shore.real m.A l ∧ x≠y ∧ Bare.RealAt m.A l t x ∧
        Fault p C.encode x ∧ Press.Orbit.issued m p x y x=D.encode ∧ Fault p D.encode y ∧
        (∀ f : Decoder, baseSafe P (output C D f) ↔ f=Bool.or ∧ test P C D x y) ∧
        (test P C D x y → ∀ G : RawCircuit,
          (∀ w : Bits, w.length=width P.w →
            Binary.observe G w=(Binary.observe C w || Binary.observe D w)) →
          p.length^3 < G.encode.length) := by
  obtain ⟨R,_,_,_,_,_,_,_,_,m,_,_,_,_,_,_,_,_,_,_,stages⟩ := Press.price_point s
  obtain ⟨u,high,_,_,_,_,a,b,y,_,_,r,e,_,aligned,_,P,f,_,_,_,group,_,_,joint,_⟩ :=
    stages (Three.threshold 131072)
  have big := Three.scale_size high P f group.1.matching.distinct
  let x := b.row (e _root_.Weave.OddCube.origin)
  let C := r.code r.last
  have actual : Bare.RealAt m.A a.val (r.clock r.last) x := by
    unfold x
    rw [aligned.latest]
    exact r.step _
  have one : Fault (Shore.page m.A a.val) C.encode x := joint.1.left
  have next : Fault (Shore.page m.A a.val)
      (Press.Orbit.issued m (Shore.page m.A a.val) x y x) y := (joint.1.travel true).1
  obtain ⟨D,bytes,_⟩ := typed_fault a.property big next
  rw [bytes] at next
  exact ⟨m,a.val,_,x,y,C,D,a.property,joint.1.distinct,actual,one,bytes,next,
    coverage actual one next,price a.property actual one next⟩

end
end FinalWeave.Borrow
#print axioms FinalWeave.Borrow.new_failure
#print axioms FinalWeave.Borrow.coverage
#print axioms FinalWeave.Borrow.price
#print axioms FinalWeave.Borrow.typed_fault
#print axioms FinalWeave.Borrow.installed
