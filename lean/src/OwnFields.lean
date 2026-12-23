import OwnAnchor
import OwnCompile

/-! Linear tests of equality with a fixed natural at any of the
three head fields. State indices too are read from the same query. -/
namespace CoastlineQ.Own.Anchor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Quant.Early
open scoped Classical
noncomputable section
variable {D : TMDesc} {w : ℕ}

def states (D : TMDesc) := (Finset.univ : Finset D.toTM.Q).toList

theorem word (off k : ℕ) (get : Native.Meta D.toTM.Q → ℕ)
    (pos : off+w≤Native.width w) (small : k<2^w)
    (whereAt : ∀ t m a v, Native.NativeFits w t m a →
      get m<2^w ∧ ∃ pre suf, Native.query D w t m a v =
        pre ++ Nat.toBits w (get m) ++ suf ∧ off=pre.length) :
    Tests D w (6*w+3) (fun _ m _ _ => get m=k) := by
  refine ⟨Words.exactWord off (Nat.toBits w k), ?_,?_,?_⟩
  · intro i h
    apply (Words.exact_shape h).trans_le
    rwa [Nat.length_toBits]
  · simpa only [Nat.length_toBits] using Words.exact_cost off (Nat.toBits w k)
  intro t m a v h
  obtain ⟨b,pre,suf,e,l⟩ := whereAt t m a v h
  refine (Words.field pre (Nat.toBits w (get m)) suf e l (by rw [Nat.length_toBits,
    Nat.length_toBits])).trans ?_
  exact ⟨Native.faithful b small,fun eq => by rw [eq]⟩

theorem control (fit : D.w<w) (q : D.toTM.Q) :
    Tests D w (6*w+3) (fun _ m _ _ => m.state=q) := by
  have bound (s : D.toTM.Q) : s.val < 2^w :=
    lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) (Nat.pow_lt_pow_right (by decide) fit)
  have hit : Tests D w (6*w+3) (fun _ m _ _ => m.state.val=q.val) := by
    apply word (D:=D) w q.val (fun m => m.state.val) (by unfold Native.width;omega) (bound q)
    intro t m a v _
    refine ⟨bound _,Nat.toBits w t,
      Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
        (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
        (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)),?_,(Nat.length_toBits ..).symm⟩
    simp only [Native.format,Native.typedInvHeader,List.append_assoc]
  apply hit.adjust le_rfl
  exact fun _ _ _ _ => Fin.ext_iff.symm

theorem work (k : ℕ) (small : k<2^w) :
    Tests D w (6*w+3) (fun _ m _ _ => m.workHead=k) := by
  apply word (D:=D) (3*w) k Native.Meta.workHead (by unfold Native.width;omega) small
  intro t m a v h
  refine ⟨h.2.2.1,Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead,
    Nat.toBits w m.outHead ++ (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)),?_,?_⟩
  · simp only [Native.format,Native.typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

theorem input (k : ℕ) (small : k<2^w) :
    Tests D w (6*w+3) (fun _ m _ _ => m.inputHead=k) := by
  apply word (D:=D) (2*w) k Native.Meta.inputHead (by unfold Native.width;omega) small
  intro t m a v h
  refine ⟨h.2.1,Nat.toBits w t ++ Nat.toBits w m.state.val,
    Nat.toBits w m.workHead ++ Nat.toBits w m.outHead ++
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)),?_,?_⟩
  · simp only [Native.format,Native.typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

theorem constant (P : Prop) : Tests D w 1 (fun _ _ _ _ => P) := by
  by_cases h : P
  · exact ⟨.tru, by simp [BoolFormula.vars], le_rfl,
      fun _ _ _ _ _ => by simp [BoolFormula.eval, h]⟩
  exact ⟨.fls, by simp [BoolFormula.vars], le_rfl,
    fun _ _ _ _ _ => by simp [BoolFormula.eval, h]⟩

def cap (D : TMDesc) (f : Map D.toTM) :=
  (Finset.univ : Finset D.toTM.Q).sup (fun q => (f q).getD 0)

theorem bounded (f : Map D.toTM) (big : cap D f<2^w) (q : D.toTM.Q) :
    (f q).getD 0<2^w :=
  lt_of_le_of_lt (Finset.le_sup (f:=fun q => (f q).getD 0) (Finset.mem_univ q)) big

theorem table_print (f : Map D.toTM) (fit : D.w<w) (big : cap D f<2^w) :
    Tests D w ((13*(states D).length+1)*(w+1)) (fun _ m _ _ => atCell (f m.state) m.workHead) := by
  have each (q : D.toTM.Q) : Tests D w (6*w+3) (fun _ m _ _ => atCell (f q) m.workHead) := by
    have e := bounded f big q
    cases h : f q with
    | none =>
      apply (constant True).adjust (by omega)
      intros; rfl
    | some k =>
      rw [h] at e
      exact work k e
  apply (Tests.collect (D:=D) (states D)
    (fun q _ m _ _ => m.state=q → atCell (f q) m.workHead)
    (fun q _ => (control fit q).implies (each q))).adjust
  · simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm w (states D).length]
    omega
  intro _ m _ _
  exact ⟨fun h => h m.state (by simp [states]) rfl,fun h _ _ e => e ▸ h⟩

end
end CoastlineQ.Own.Anchor
#print axioms CoastlineQ.Own.Anchor.table_print
#print axioms CoastlineQ.Own.Anchor.input
