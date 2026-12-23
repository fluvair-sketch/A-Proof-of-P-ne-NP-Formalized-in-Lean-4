import OwnCubeOriginSame

/-! Each defect occupies exactly one row of every minimal core.
Different keys give disjoint semantic classes. All members of
these classes are outside the globally mandatory literal names. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)
variable {j t : ℕ} {A : TM j} {x : Qualified A} {z p : Bits} {a : Addr} {C : RawCircuit}
    {I : Type} {g : I → Bits} {T : Finset Bits}

structure Classes (p : Bits) (g : I → Bits) : Prop where
  fee : ∀ i, (g i).length≤p.length^3
  init : ∀ i, ∀ r∈misses p (g i), Aliases.init p r
  equal : ∀ i, ∀ r∈misses p (g i), ∀ s∈misses p (g i), Semantic.same p r s
  apart : ∀ i l, i≠l → Disjoint (misses p (g i)) (misses p (g l))

theorem class_at (h : Class A x a C) (dist : distinctB a=true) :
    z∈misses (Shore.page A x.val) C.encode ↔ Initial (packet A x) a z := by
  have valid : Shore.page A x.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A _
  rw [missed,Feedback.Native.demand,Shore.applies,and_iff_right valid]
  constructor
  · exact fun bad => (h.2 _).mp bad.2
  exact fun key => ⟨size dist key,(h.2 _).mpr key⟩

theorem assemble {a : I → Addr} {C : I → RawCircuit}
    (different : Function.Injective a) (ok : ∀ i, distinctB (a i)=true)
    (codes : ∀ i, Class A x (a i) (C i)) :
    Classes (Shore.page A x.val) (fun i => (C i).encode) := by
  have go (i) (r) := class_at (z:=r) (codes i) (ok i)
  refine ⟨fun i => (codes i).1.2,fun i r h => (spelling (ok i) ((go i r).mp h)).1,
    fun i r h s k => Semantic.lift (same (ok i) ((go i r).mp h) ((go i s).mp k)),?_⟩
  intro i l ne
  apply Finset.disjoint_left.mpr
  intro r h k
  have one := (go i r).mp h
  have two := (go l r).mp k
  exact ne (different (Trial.initial.inj (Option.some.inj (one.symm.trans two))))

theorem Classes.outside (classes : Classes p g) (valid : p∈Shore.dom)
    (no : p∉Shore.Q) (i : I) :
    Disjoint (misses p (g i)) (forcedSet p) :=
  Finset.disjoint_left.mpr fun _ h => init_outside valid no (classes.init i _ h)

theorem Classes.point (classes : Classes p g) (core : Core p T) (i : I) :
    ∃! r, r∈T ∧ r∈misses p (g i) := by
  obtain ⟨r,inT,bad⟩ := excludes core (classes.fee i)
  exact ⟨r,⟨inT,bad⟩,fun s m =>
    Semantic.unique core m.1 inT (classes.equal i s m.2 r bad)⟩

theorem Classes.mandatory (classes : Classes p g) (i : I) (bad : z∈misses p (g i)) :
    Semantic.mandatory p z := by
  intro K core
  obtain ⟨y,m,hit⟩ := excludes core (classes.fee i)
  exact ⟨y,m,classes.equal i z bad y hit⟩

theorem Classes.names (classes : Classes p g) (valid : p∈Shore.dom)
    (core : Core p T) (i : I) : 2^(5*(2*p.length+3))≤(misses p (g i)).card := by
  obtain ⟨r,_,bad⟩ := excludes core (classes.fee i)
  obtain ⟨U,n,all⟩ := Aliases.group (classes.init i _ bad)
  have inc : U⊆misses p (g i) := by
    intro y m
    have eq := all _ m
    exact missed.mpr ⟨eq.1.trans (missed.mp bad).1,mt (eq.2 _).mp (missed.mp bad).2⟩
  have le := Finset.card_le_card inc
  rwa [n,Aliases.clock_width valid] at le

theorem Classes.distinct (classes : Classes p g) (core : Core p T) : Function.Injective g := by
  intro i j eq
  obtain ⟨z,_,bad⟩ := excludes core (classes.fee i)
  exact Classical.byContradiction fun ne =>
    Finset.disjoint_left.mp (classes.apart i j ne) bad (eq ▸ bad)

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.assemble
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.point
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.mandatory
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.names
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.distinct
