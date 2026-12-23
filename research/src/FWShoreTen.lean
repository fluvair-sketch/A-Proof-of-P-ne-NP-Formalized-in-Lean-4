import FWShoreBound

/-! On the original packet, one raw position breaks a chosen incompatible
    group. Budget ten positions at every N >= 1024. Any ten named groups
    can then be broken together, but a fresh group is forced on a real
    packet. This is not a bound on the number of alternative cube indices. -/
namespace FinalWeave.ShoreGuard
open Complexity Complexity.TM
open KnotRoundTrip.Next
open KnotRoundTrip.Next.Coast.Native (Bits width)
open CoastlineQ CoastlineQ.Own Quant
open ShoreFeature (label wires)
open scoped Classical
noncomputable section
variable {j l : ℕ} {A : TM j} {P : Packet}

def kind (P : Packet) (S : Links) :=
  critical P S ∧ ∀ p∈S, p.1.length=width P.w ∧ p.2.length=width P.w

theorem distinct_pair (ok : safe P ∅) {S : Links} (h : kind P S) :
    ∃ p ∈ S, p.1≠p.2 := by
  by_contra! same
  obtain ⟨U,r,_,d⟩ := feasible.mp ok
  apply h.1.1
  refine feasible.mpr ⟨U,r,?_,d⟩
  intro p m
  rw [same p m]

theorem separate_groups (ok : safe P ∅) (G : Finset Links) (src : ∀ S∈G, kind P S) :
    ∃ I : List (Fin (width P.w)), I.length=G.card ∧
      ∀ S∈G, ¬ S ⊆ joins P (wires I) := by
  have pick (S : ↥G) :
      ∃ i : Fin (width P.w), ∃ p∈S.val, Coast.Table.atBit p.1 i.val ≠ Coast.Table.atBit p.2 i.val := by
    have h := src S.val S.property
    obtain ⟨p,m,diff⟩ := distinct_pair ok h
    obtain ⟨a,b⟩ := h.2 p m
    obtain ⟨i,l,t⟩ := Coast.Table.split_bit a b diff
    exact ⟨⟨i,l⟩,p,m,t⟩
  choose f h using pick
  let I := G.attach.toList.map f
  refine ⟨I,by simp [I],?_⟩
  intro S m sub
  let s : ↥G := ⟨S,m⟩
  obtain ⟨p,mem,neq⟩ := h s
  have on : f s ∈ I := List.mem_map.mpr ⟨s,by simp,rfl⟩
  have eq := (joined.mp (sub mem)).2.2
  rw [(ShoreFeature.wires_exact I _ 0).1,(ShoreFeature.wires_exact I _ 0).1] at eq
  exact neq (List.map_inj_left.mp eq _ on)

theorem ten_fee {N : ℕ} (big : 1024≤N) :
    Coast.Table.price (14*N+27) 16386 ≤ N^3 := by
  have cubic : 1048576 * N ≤ N^3 := by
    have h : 1024^2 ≤ N^2 := Nat.pow_le_pow_left big 2
    rw [show (3:ℕ)=2+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_right N h
  unfold Coast.Table.price
  apply le_trans _ cubic
  linarith only [big]

theorem ten_positions (big : 1024≤(Shore.page A l).length)
    (I : List (Fin (width (Select.packet A l).w))) (len : I.length≤10) :
    priced A l (wires I) := by
  let P := Select.packet A l
  let e := wires I
  let k := 2^e.length / 2
  have d : e.length≤10 := by simpa [e,wires] using len
  have cap : k ≤ 512 := Nat.div_le_div_right (Nat.pow_le_pow_right (by decide : 0<2) d)
  obtain ⟨_,bound,leg⟩ := ShoreFeature.wires_exact I [] k
  have small : ShoreFeature.gates e k ≤ 16386 := by
    rw [show e = wires I from rfl,bound]
    unfold ShoreTable.gates
    exact Nat.add_le_add_left (Nat.mul_le_mul (by omega : 3*I.length+2≤32) cap) 2
  have w : width P.w=14*(Shore.page A l).length+27 := by
    change 7*Shore.span A l+6=_
    rw [Shore.time_level]
    omega
  refine ⟨leg,(bill_le P e (completed P e)).trans ?_⟩
  unfold ceiling
  rw [w]
  exact (Coast.Table.mono small).trans (ten_fee big)

theorem escape_ten (own : Shore.real A l) (big : 1024≤(Shore.page A l).length)
    (G : Finset Links) (size : G.card≤10) (src : ∀ S∈G, kind (Select.packet A l) S) :
    let P := Select.packet A l
    ∃ I : List (Fin (width P.w)), I.length=G.card ∧ priced A l (wires I) ∧
      (∀ S∈G, ¬S ⊆ joins P (wires I)) ∧
      ∃ T, kind P T ∧ T∉G ∧ T ⊆ joins P (wires I) ∧ T.card ≤ 6 * 2^G.card + 1 := by
  intro P
  obtain ⟨I,count,sep⟩ := separate_groups (natural own) G src
  have price := ten_positions big I (count.le.trans size)
  obtain ⟨T,sub,_,cap,crit⟩ := short_core own price
  refine ⟨I,count,price,sep,T,⟨crit,fun p m => ?_⟩,fun m => sep T m sub,sub,?_⟩
  · have h := joined.mp (sub m)
    exact ⟨h.1,h.2.1⟩
  have n := number_le P (wires I)
  rw [show (wires I).length=G.card by simp [wires,count]] at n
  exact cap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 n) 1)

theorem many_groups (own : Shore.real A l) (big : 1024≤(Shore.page A l).length)
    (k : ℕ) (le : k≤11) :
    ∃ G : Finset Links, G.card=k ∧ ∀ S∈G, kind (Select.packet A l) S := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨G,num,src⟩ := ih (by omega)
    obtain ⟨_,_,_,_,T,h,new,_,_⟩ := escape_ten own big G (by omega) src
    exact ⟨insert T G,by rw [Finset.card_insert_of_notMem new,num],
      fun S m => (Finset.mem_insert.mp m).elim (fun e => e.symm ▸ h) (src S)⟩

end
end FinalWeave.ShoreGuard
#print axioms FinalWeave.ShoreGuard.separate_groups
#print axioms FinalWeave.ShoreGuard.ten_positions
#print axioms FinalWeave.ShoreGuard.escape_ten
#print axioms FinalWeave.ShoreGuard.many_groups
