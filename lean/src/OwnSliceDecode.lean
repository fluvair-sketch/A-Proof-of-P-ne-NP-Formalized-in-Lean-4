import OwnSliceOriginal

/-! The native closure decoder uses the whole fixed-width row.
There is no freedom to vary padding bits once its fields are fixed. -/
namespace CoastlineQ.Own.Slice.Code
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {w t l i : ℕ} {x y : Bits} {Q : Type} {state : ℕ → Option Q}
  {m : Meta Q} {a : Addr} {v : NativeJoin.Old}

private theorem top (h : decodeTrialBits (k:=2) w state x=some (.closure t m a v)) :
    x.length=trialBitLength 2 w ∧ readNatField x 0 2=1 := by
  unfold decodeTrialBits at h
  split at h
  · contradiction
  rename_i good
  refine ⟨not_not.mp good,?_⟩
  dsimp only at h
  split at h
  all_goals first | rfl | assumption | contradiction | skip
  all_goals cases hs : state (readNatField x (2+w) w) <;> simp [hs,Option.bind] at h

private theorem add (size : x.length=y.length)
    (prev : x.take i=y.take i) (same : readNatField x i w=readNatField y i w)
    (place : i+w=l) : x.take l=y.take l := by
  have data : (x.drop i).take w=(y.drop i).take w :=
    Nat.fromBits_inj_of_length_eq (by simp [size]) same
  rw [←place,List.take_add,List.take_add,prev,data]

private theorem address {b : Fin 2} (agree : initialAddr w x b=initialAddr w y b) :
    let k := 2+5*w+b.val*(w+1)
    (x[k]?.getD false=y[k]?.getD false) ∧
      readNatField x (k+1) w=readNatField y (k+1) w := by
  dsimp only
  unfold initialAddr at agree
  dsimp only at agree
  split at agree <;> split at agree
  all_goals first | contradiction | skip
  · rename_i h g
    exact ⟨h.trans g.symm,Writable.out.inj agree⟩
  · rename_i h g
    exact ⟨(Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr g).symm,Writable.work.inj agree⟩

private theorem addr (size : x.length=trialBitLength 2 w) (sy : x.length=y.length)
    (b : Fin 2) (agree : initialAddr w x b=initialAddr w y b)
    (idx : i=2+5*w+b.val*(w+1)) (prev : x.take i=y.take i) (place : i+1+w=l) :
    x.take l=y.take l := by
  have h := address agree
  rw [←idx] at h
  have lt : i<x.length := by
    rw [size,trialBitLength,idx]
    fin_cases b <;> simp <;> omega
  have right : i<y.length := lt.trans_eq sy
  have bits := h.1
  rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem right] at bits
  have e : x[i]?=y[i]? := by
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem right]
    exact congrArg some (show x[i]=y[i] from bits)
  apply add sy _ h.2 place
  rw [List.take_add_one,List.take_add_one,e,prev]

private theorem symbol (o : ℕ) (agree : closureOldSymbol x o=closureOldSymbol y o) :
    readNatField x o 2=readNatField y o 2 := by
  have low (z : Bits) : readNatField z o 2<4 :=
    (Nat.fromBits_lt_pow_length _).trans_le
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (List.length_take_le 2 (z.drop o)))
  have a := low x
  have b := low y
  unfold closureOldSymbol at agree
  generalize readNatField x o 2=r at *
  generalize readNatField y o 2=s at *
  interval_cases r <;> interval_cases s <;> first | rfl | contradiction

theorem inject (one : ∀ i k q, state i=some q → state k=some q → i=k)
    (h : decodeTrialBits (k:=2) w state x=some (.closure t m a v))
    (k : decodeTrialBits (k:=2) w state y=some (.closure t m a v)) : x=y := by
  obtain ⟨sx,tx⟩ := top h
  obtain ⟨sy,ty⟩ := top k
  have len := sx.trans sy.symm
  obtain ⟨t₁,q₁,i₁,w₁,o₁,a₁,v₁⟩ := closure_decoded_original_fields _ _ _ _ _ _ h
  obtain ⟨t₂,q₂,i₂,w₂,o₂,a₂,v₂⟩ := closure_decoded_original_fields _ _ _ _ _ _ k
  have h0 := add len (by rfl) (tx.trans ty.symm) rfl
  have h1 := add len h0 (t₁.symm.trans t₂) rfl
  have h2 := add len h1 (one _ _ _ q₁ q₂) (by omega : 2+w+w=2+2*w)
  have h3 := add len h2 (i₁.symm.trans i₂) (by omega : 2+2*w+w=2+3*w)
  have h4 := add len h3 (w₁.symm.trans w₂) (by omega : 2+3*w+w=2+4*w)
  have h5 := add len h4 (o₁.symm.trans o₂) (by omega : 2+4*w+w=2+5*w)
  have eq := a₁.symm.trans a₂
  have h6 := addr sx len 0 (congrFun eq 0) (by simp) h5 rfl
  have h7 := addr sx len 1 (congrFun eq 1) (by simp;omega) h6
    (l:=2+5*w+2*(w+1)) (by omega)
  let n := 2+5*w+2*(w+1)
  have vt (j : Tickets.Slot) : readNatField x (n+2*rowIndex j) 2=readNatField y (n+2*rowIndex j) 2 :=
    symbol _ (congrFun (v₁.symm.trans v₂) j)
  have h8 := add len h7 (vt (.inl 0)) rfl
  have h9 := add len h8 (vt (.inl 1)) rfl
  have ha := add len h9 (vt (.inr false)) rfl
  have hb := add len ha (vt (.inr true)) (l:=trialBitLength 2 w) rfl
  rw [←sx,List.take_length,len,List.take_length] at hb
  exact hb

theorem native {D : TMDesc} (i k : ℕ) (q : D.toTM.Q)
    (a : nativeTrialDecodeState D i=some q) (b : nativeTrialDecodeState D k=some q) : i=k := by
  unfold nativeTrialDecodeState at a b
  split at a <;> split at b <;> first | contradiction | exact congrArg Fin.val (Option.some.inj (a.trans b.symm))

end
end CoastlineQ.Own.Slice.Code
#print axioms CoastlineQ.Own.Slice.Code.inject
#print axioms CoastlineQ.Own.Slice.Code.native
