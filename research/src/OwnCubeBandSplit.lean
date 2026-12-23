import OwnCubeBandData
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Expose the most significant free bit. All words in the false half
    precede every word in the true half under little-endian decoding. -/
namespace CoastlineQ.Own.Cube.Band
open scoped Classical
noncomputable section
variable {n : ℕ} {P : Bits → Prop} {s : Bits}

theorem mem_group {x : Fin n → Bool} : x∈group P n s ↔ P (text x s) := by
  simp [group]

theorem text_snoc (b : Bool) (x : Fin n → Bool) (s : Bits) :
    text ((Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) (b,x)) s = text x (b::s) := by
  change text (Fin.snoc (α:=fun _ : Fin (n+1) => Bool) x b) s = _
  rw [text,List.ofFn_succ',List.concat_eq_append,List.append_assoc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  rfl

theorem split_count (P : Bits → Prop) (n : ℕ) (s : Bits) :
    (group P (n+1) s).card =
      (group P n (false::s)).card + (group P n (true::s)).card := by
  rw [group,Finset.card_filter,←Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [text_snoc,Finset.sum_boole,Nat.cast_id]
  exact Nat.add_comm _ _

theorem ordered (x y : Fin n → Bool) (s : Bits) :
    Nat.fromBitsLE (text x (false::s)) < Nat.fromBitsLE (text y (true::s)) := by
  induction n with
  | zero =>
    simp only [text,List.ofFn_zero,List.nil_append,Nat.fromBitsLE_cons,Bool.false_eq_true,
      ite_false,ite_true]
    omega
  | succ n ih =>
    have later := ih (fun i => x i.succ) (fun i => y i.succ)
    unfold text at later ⊢
    rw [List.ofFn_succ,List.ofFn_succ,List.cons_append,List.cons_append,
      Nat.fromBitsLE_cons,Nat.fromBitsLE_cons]
    split_ifs <;> omega

theorem Lower.child (h : Lower P (n+1) s) (b : Bool) : Lower P n (b::s) := by
  obtain ⟨w,l,ok,low⟩ := h
  refine ⟨w,by rw [List.length_cons];omega,ok,fun x => ?_⟩
  rw [←text_snoc]
  exact low _

theorem Upper.child (h : Upper P (n+1) s) (b : Bool) : Upper P n (b::s) := by
  obtain ⟨w,l,ok,high⟩ := h
  refine ⟨w,by rw [List.length_cons];omega,ok,fun x => ?_⟩
  rw [←text_snoc]
  exact high _

theorem from_left (nonempty : 0<(group P n (false::s)).card) : Lower P n (true::s) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp nonempty
  exact ⟨text x (false::s),by simp [text],mem_group.mp hx,fun y => (ordered x y s).le⟩

theorem from_right (nonempty : 0<(group P n (true::s)).card) : Upper P n (false::s) := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp nonempty
  exact ⟨text y (true::s),by simp [text],mem_group.mp hy,fun x => (ordered x y s).le⟩

end
end CoastlineQ.Own.Cube.Band
#print axioms CoastlineQ.Own.Cube.Band.split_count
#print axioms CoastlineQ.Own.Cube.Band.ordered
