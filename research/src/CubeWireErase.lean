import CubeWireMatch

/-! A single equality test, followed by a veto. The bit flags are
consumed by the comparison itself. No answer bit is appended. -/
namespace KnotRoundTrip.Next.Saturation.Wire
open Complexity Complexity.CircuitCode CoastlineQ
open NativeJoin (stores extendsPins)
open scoped Classical
noncomputable section
variable {w : ℕ} {B C : RawCircuit} {x y : W}

theorem evaluate (wf : C.WellFormed x.length) (pos : 0<x.length) (eq : y.length=x.length) :
    (circuit x.length C y).TopologicallyWellFormed x.length ∧
      (Quant.Binary.observe (circuit x.length C y) x=true ↔
       Quant.Binary.observe C x=true ∧ x≠y) := by
  let s := x.length+C.length
  let E := C++[seed]++chain s 0 y
  obtain ⟨start,trueBit⟩ := seed_at wf.2 pos
  obtain ⟨retain,v,compare,bits⟩ := run (y:=y) (i:=0) trueBit (by simp;omega) (by omega)
  have first : stores E x (s-1) (Quant.Binary.observe C x) :=
    retain (start (base_pin wf))
  have hit := (NativeJoin.push .and false true first compare).2
  change stores (E++[finish x.length C y]) x (x.length+E.length)
    ((finish x.length C y).eval (Quant.Binary.observe C x) v) at hit
  have meaning : v=true ↔ x=y := by
    rw [bits,List.drop_zero,eq,List.take_length,and_iff_right rfl]
  refine ⟨top_of_pin hit,?_⟩
  change ((E++[finish x.length C y]).eval? x).getD false=true ↔ _
  rw [NativeJoin.output hit,Option.getD_some]
  have ans : (finish x.length C y).eval (Quant.Binary.observe C x) v =
      (Quant.Binary.observe C x && !v) := by
    cases Quant.Binary.observe C x <;> cases v <;> rfl
  rw [ans,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,meaning]

theorem valid (wf : C.WellFormed w) (pos : 0<w) (len : y.length=w) :
    (circuit w C y).WellFormed w ∧
    ∀ x : W, x.length=w → (Quant.Binary.observe (circuit w C y) x=true ↔
      Quant.Binary.observe C x=true ∧ x≠y) := by
  subst w
  refine ⟨⟨?_,(evaluate (x:=y) wf pos rfl).1⟩,fun u e => ?_⟩
  · exact List.length_pos_iff.mp (by rw [size];omega)
  have law := evaluate (x:=u) (e.symm ▸ wf) (e.symm ▸ pos) e.symm
  rw [e] at law
  exact law.2

open KnotRoundTrip.Next.Coast.Native
variable {P : Quant.Packet}

def edited (P : Quant.Packet) (C : RawCircuit) (a : Addr) :=
  circuit (width P.w) C (Wide.before P a)

theorem works (wf : C.WellFormed (width P.w)) (a : Addr) :
    (edited P C a).WellFormed (width P.w) ∧ Wide.remove P a C (edited P C a) := by
  have u : (Wide.before P a).length=width P.w := fixed ..
  obtain ⟨ok,same⟩ := valid wf (by unfold width;omega) u
  exact ⟨ok,fun _ _ _ _ => same _ (fixed ..)⟩

theorem duplicate {Q : P.D.toTM.Q → Prop} (ctrl : Own.Bare.Protection P Q)
    (old : Own.Bare.Controls P Q C) (wf : C.WellFormed (width P.w))
    (room : Head.room P) (fit : P.D.w<P.w)
    (a : Addr) (dup : ¬Function.Injective a)
    (bounded : ∀ i, addressAtMost (2^P.w-1) (a i)) (r : W) :
    clears P.D P.w P.d P.cfg P.state (edited P C a) r := by
  have edit := (works (P:=P) wf a).2
  change testTrialBits P.D.toTM P.cfg P.d P.w P.state (Own.inv P (edited P C a)) r=true
  rw [testTrialBits]
  cases h : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some trial =>
    cases trial with
    | initial k =>
      simp only [testTrial]
      split
      · rename_i diff
        apply (edit ..).mpr
        refine ⟨(Own.Bare.unclip old _ _ _ _ (Quant.Stop.initialBound h)).mpr ctrl.init,
          fun e => ?_⟩
        have ne := (Coast.Native.injective fit (Head.first_fits room (Quant.Stop.initialBound h))
          (Head.first_fits room bounded) e).2.2.1
        exact dup (ne ▸ (distinctB_correct _).mp diff)
      rfl
    | closure t m k v => exact Wide.later room ctrl old edit h
    | forbid t m k v =>
      simp only [testTrial]
      split
      · rename_i active
        have ne : Own.inv P (edited P C a) t m k v≠true := fun yes => ctrl.no
          (active.2.1 ▸ (Own.Bare.unclip old _ _ _ _ (Quant.Stop.forbidBound h)).mp
            ((edit _ _ _ _).mp yes).1)
        rw [Bool.eq_false_iff.mpr ne];rfl
      rfl

end
end KnotRoundTrip.Next.Saturation.Wire
