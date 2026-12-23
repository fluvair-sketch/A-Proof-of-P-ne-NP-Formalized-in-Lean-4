import OwnOutPrintData
import OwnSlots

/-! Print both output guards as formulas over the original query.
Only input wires of the empty circuit are reused. Each address bit
comparison pays for both implications and both copies of its inputs. -/
namespace CoastlineQ.Own.OutPrint
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast
open Native (Meta Addr Ink Writable NativeFits)
open Quant.Early
open scoped Classical
noncomputable section

variable {D : TMDesc} {w n : ℕ}

private theorem single {P : Check D}
    (a : Bus.Has (Bus.panel D w) [] (fun x => P x.t x.m x.a x.v)) : Tests D w 1 P := by
  obtain ⟨i,l,read⟩ := a
  refine ⟨BoolFormula.var i,?_,le_rfl,?_⟩
  · intro j h
    simp only [BoolFormula.vars,Finset.mem_singleton] at h
    subst j
    exact l
  intro t m a v fit
  obtain ⟨s,run,hit⟩ := read ⟨t,m,a,v,fit⟩
  have eq : (Native.query D w t m a v).toArray = s := Option.some.inj run
  rw [← eq] at hit
  change (Native.query D w t m a v).toArray[i]? = some (decide (P t m a v)) at hit
  simpa only [BoolFormula.eval,Table.atBit,List.getElem?_toArray,Option.getD_some,
    decide_eq_true_eq] using
    (show ((Native.query D w t m a v).toArray[i]?).getD false = true ↔ P t m a v by
      rw [hit,Option.getD_some,decide_eq_true_eq])

private def digit (i a : ℕ) := a / 2^i % 2 = 1

private theorem digits {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w)
    (eq : ∀ i < w, digit i a ↔ digit i b) : a = b := by
  induction w generalizing a b with
  | zero => rw [pow_zero] at ha hb; omega
  | succ w ih =>
    have low := eq 0 (Nat.succ_pos _)
    simp only [digit,pow_zero,Nat.div_one] at low
    have high : a/2 = b/2 := by
      apply ih
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mpr (by rw [← pow_succ]; exact ha)
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mpr (by rw [← pow_succ]; exact hb)
      intro i hi
      simpa only [digit,Nat.div_div_eq_div_mul,pow_succ'] using eq (i+1) (by omega)
    omega

private theorem match_out (i : Fin 2) (target : Meta D.toTM.Q → ℕ)
    (small : ∀ t m a, NativeFits (k := 2) w t m a → target m < 2^w)
    (reads : ∀ j < w, Tests D w 1 (fun _ m _ _ => digit j (target m))) :
    Tests D w (10*w+3) (fun _ m a _ => a i = Writable.out (target m)) := by
  have top := Bus.initial (Bus.panel D w)
  have tag : Tests D w 1 (fun _ _ a _ => Bus.isOut (a i) = true) :=
    single (Bus.side (D := D) (w := w) i top)
  have loc := Bus.number (D := D) (w := w) i top
  have each (j : ℕ) (hj : j < w) :
      Tests D w 9 (fun _ m a _ => digit j (index (a i)) ↔ digit j (target m)) := by
    have l : Tests D w 1 (fun _ _ a _ => digit j (index (a i))) := single (loc.reads j hj)
    have r := reads j hj
    apply ((l.implies r).both (r.implies l)).adjust le_rfl
    intro _ _ _ _
    exact ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩
  have all := Tests.collect (D := D) (List.range w)
    (fun j _ m a _ => digit j (index (a i)) ↔ digit j (target m))
    (fun j hj => each j (List.mem_range.mp hj))
  obtain ⟨F,vars,price,eval⟩ := tag.both all
  refine ⟨F,vars,by rw [List.length_range] at price; omega,?_⟩
  intro t m a v fit
  refine (eval t m a v fit).trans ?_
  constructor
  · rintro ⟨side,agree⟩
    have same : index (a i) = target m := digits (loc.fit ⟨t,m,a,v,fit⟩)
      (small t m a fit) (fun j l => agree j (List.mem_range.mpr l))
    cases e : a i <;> rw [e] at same side <;> first | contradiction | exact congrArg _ same
  intro eq
  dsimp only at eq ⊢
  rw [eq]
  exact ⟨rfl, fun _ _ => Iff.rfl⟩

private theorem head (D : TMDesc) (w : ℕ) (i : Fin 2) :
    Tests D w (10*w+3) (fun _ m a _ => a i = Writable.out m.outHead) :=
  match_out i Meta.outHead (fun _ _ _ fit => fit.2.2.2.1) (fun j hj =>
    single ((Bus.out (D := D) (w := w) (Bus.initial (Bus.panel D w))).reads j hj))

private theorem fixed (D : TMDesc) (i : Fin 2) {r : ℕ} (small : r < 2^w) :
    Tests D w (10*w+3) (fun _ _ a _ => a i = Writable.out r) :=
  match_out i (fun _ => r) (fun _ _ _ _ => small) (fun j _ => Anchor.constant (digit j r))

private theorem symbol (D : TMDesc) (w : ℕ) (i : Fin 2) (g : Γ) :
    Tests D w 15 (fun _ _ _ v => v i = g) := by
  refine ⟨Words.exactWord (Bus.letterPos w i) (Native.initialValueBits g),?_,?_,?_⟩
  · intro j h
    have b := Words.exact_shape h
    rw [Native.val_size,Bus.letterPos] at b
    unfold Native.width
    split at b <;> omega
  · simpa only [Native.val_size] using
      Words.exact_cost (Bus.letterPos w i) (Native.initialValueBits g)
  intro t m a v fit
  obtain ⟨pre,suf,e,off⟩ := Bus.ink_at D w i ⟨t,m,a,v,fit⟩
  refine (Words.field pre (Native.initialValueBits (v i)) suf e off
    (by rw [Native.val_size,Native.val_size])).trans ?_
  exact ⟨fun e => Native.symbols e,fun e => congrArg _ e⟩

private theorem visible (fit : D.w < w) (seen : D.toTM.Q → Γ → Prop) (i : Fin 2) :
    Tests D w (4*((6*w+7)*(Anchor.states D).length+19)+1)
      (fun _ m _ v => seen m.state (v i)) := by
  let L := [Γ.start,Γ.blank,Γ.zero,Γ.one]
  have table := Tests.collect (D := D) L (fun g _ m _ v => v i = g → seen m.state g)
    (fun g _ => (symbol D w i g).implies (Park.state fit (fun q => seen q g)))
  apply table.adjust
  · rw [show L.length = 4 by rfl,Nat.mul_comm _ 4]
    omega
  intro t m a v
  exact ⟨fun h => h (v i) (by cases v i <;> simp [L]) rfl,
    fun h g _ e => e ▸ h⟩

private theorem both_slots (P : Fin 2 → Check D) (h : ∀ i, Tests D w n (P i)) :
    Tests D w (n+n+1) (fun t m a v => ∀ i, P i t m a v) := by
  apply ((h 0).both (h 1)).adjust le_rfl
  intro t m a v
  constructor
  · intro e i
    fin_cases i
    · exact e.1
    exact e.2
  exact fun e => ⟨e 0,e 1⟩

theorem linear (D : TMDesc) :
    ∃ K : ℕ, ∀ (ok : D.toTM.Q → Prop) (seen : D.toTM.Q → Γ → Prop)
      (r : ℕ) (g : Γ) (w : ℕ), D.w < w → r < 2^w →
      Quant.Early.Tests D w (K*(w+1)) (fun _ m a v => condition ok seen r g m a v) := by
  refine ⟨63*(Anchor.states D).length+224,?_⟩
  intro ok seen r g w fit small
  have at_head := both_slots (D := D)
    (fun i _ m a v => a i = Writable.out m.outHead → seen m.state (v i))
    (fun i => (head D w i).implies (visible fit seen i))
  have at_cell := both_slots (D := D)
    (fun i _ _ a v => a i = Writable.out r → v i = g)
    (fun i => (fixed D i small).implies (symbol D w i g))
  apply ((Park.state fit ok).both (at_head.both at_cell)).adjust
  · simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_comm w (Anchor.states D).length]
    omega
  intros
  rfl

end
end CoastlineQ.Own.OutPrint
#print axioms CoastlineQ.Own.OutPrint.linear
