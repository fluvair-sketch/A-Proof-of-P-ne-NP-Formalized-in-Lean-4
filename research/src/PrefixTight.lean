import PrefixRate
import WallControl

/-!
Matching exponents for the one-way residual index of the public K15
circuit, and for its sum over distinct spatial cuts. A length budget
allows all input lengths up to the budget. No efficient local evaluation
or factoring of a computational history through a static index is assumed.
-/
namespace Elevator.Residual
open Complexity Finset KnotRoundTrip.Next PrefixParse
open scoped Classical
noncomputable section

def Local (L j b : ℕ) := ∃ color : Bits → (Fin b → Bool),
  ∀ x y : Bits, x.length=j → y.length=j → color x=color y → row L x=row L y

variable {L m j b k : ℕ}
theorem restrict (e : Capacity L b) (j : ℕ) : Local L j b := by
  obtain ⟨c,p⟩ := e
  exact ⟨c,fun x y _ _ => p x y⟩

theorem finite (L j : ℕ) : ∃ b, Local L j b := by
  have g : L≤(L+1)^4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  exact ⟨_,restrict (ceiling (by omega) g) j⟩

def width (L j : ℕ) := Nat.find (finite L j)
def total (L : ℕ) := ∑ j ∈ range (L+1), width L j

theorem upper (pos : 0<m) (cap : L≤m^4) :
    (∀ j, width L j ≤ 4*m^3+20*m+5) ∧
    total L ≤ (L+1)*(4*m^3+20*m+5) := by
  have h (i : ℕ) : width L i ≤ 4*m^3+20*m+5 :=
    Nat.find_min' (finite L i) (restrict (ceiling pos cap) i)
  refine ⟨h,?_⟩
  have q := sum_le_sum (s:=range (L+1)) (fun i _ => h i)
  simpa only [total,sum_const,card_range,smul_eq_mul] using q

def first (u : Inside.Data k) (i : ℕ) := Wall.left u ++ (Floor.gapCode k).take i
def last (v : Inside.Data k) (i : ℕ) := (Floor.gapCode k).drop i ++ Wall.right v
theorem both (u v : Inside.Data k) (i : ℕ) :
    first u i ++ last v i = Wall.input u v := by
  rw [Wall.structure_word,first,last,List.append_assoc,← List.append_assoc (List.take _ _),
    List.take_append_drop]

theorem position (u : Inside.Data k) (i : Fin (Inside.cuts k)) :
    (first u i.val).length=Wall.originCut k+i.val := by
  rw [first,List.length_append,Wall.left_len,List.length_take,
    min_eq_left (i.isLt.le.trans (Floor.span_gap _))]

theorem lower_at (room : Wall.N k≤L) (i : Fin (Inside.cuts k))
    (h : Local L (Wall.originCut k+i.val) b) : k^3≤b := by
  obtain ⟨c,l⟩ := h
  have read (u v : Inside.Data k) : last v i.val ∈ row L (first u i.val) ↔ u=v := by
    simp only [row,Set.mem_ofPred_eq,both,Wall.dimension,and_iff_right room,Wall.language]
  have inj : Function.Injective (fun u : Inside.Data k => c (first u i.val)) := by
    intro u v e
    apply (read u v).mp
    rw [l _ _ (position u i) (position v i) e]
    exact (read v v).mpr rfl
  have t := Fintype.card_le_of_injective _ inj
  rw [Inside.population,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at t
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp t

theorem lower (room : Wall.N k≤L) :
    (∀ i : Fin (Inside.cuts k), k^3 ≤ width L (Wall.originCut k+i.val)) ∧
    64*k^7 ≤ total L := by
  have each (i : Fin (Inside.cuts k)) : k^3 ≤ width L (Wall.originCut k+i.val) :=
    lower_at room i (Nat.find_spec (finite _ _))
  refine ⟨each,?_⟩
  let loc := fun i : Fin (Inside.cuts k) => Wall.originCut k+i.val
  have inj : Function.Injective loc := fun _ _ h => Fin.ext (Nat.add_left_cancel h)
  have sub : univ.image loc ⊆ range (L+1) := by
    intro j h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    let u : Inside.Data k := fun _ => false
    have t := Wall.dimension u u
    rw [← both u u i.val,List.length_append,position u i] at t
    rw [mem_range]
    unfold loc
    omega
  calc
    64*k^7 = ∑ _i : Fin (Inside.cuts k), k^3 := by
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Inside.cuts];ring
    _ ≤ ∑ i, width L (loc i) := sum_le_sum (fun i _ => each i)
    _ = ∑ j ∈ univ.image loc, width L j := (sum_image inj.injOn).symm
    _ ≤ total L := sum_le_sum_of_subset sub

theorem sharp (pos : 0<m) (bot : (m-1)^4<L) (top : L≤m^4) :
    let k := (m-1)/13
    (∀ i : Fin (Inside.cuts k), k^3≤width L (Wall.originCut k+i.val)) ∧
    (∀ j, width L j ≤ 4*m^3+20*m+5) ∧
    64*k^7 ≤ total L ∧ total L≤(L+1)*(4*m^3+20*m+5) := by
  intro k
  obtain ⟨each,sum⟩ := upper pos top
  by_cases p : 0<k
  · have le : 13*k≤m-1 := Nat.mul_div_le _ _
    have room : Wall.N k≤L := calc
      Wall.N k ≤ 28000*k^4 := (Wall.bounds _ p).2
      _ ≤ (13*k)^4 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (by decide)
      _ ≤ (m-1)^4 := Nat.pow_le_pow_left le _
      _ ≤ L := bot.le
    obtain ⟨lo,w⟩ := lower room
    exact ⟨lo,each,w,sum⟩
  · rw [show k=0 by omega]
    exact ⟨fun i => by simp,each,by simp,sum⟩

end
end Elevator.Residual
#print axioms Elevator.Residual.lower_at
#print axioms Elevator.Residual.sharp
