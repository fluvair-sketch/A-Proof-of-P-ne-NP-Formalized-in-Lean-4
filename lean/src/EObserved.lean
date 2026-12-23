import EBinary
import EBlock

/-! Equality simultaneously at the parent and at each of the two
literal, one-bit extensions. The original raw pairing and all seeds
and binary operations are used. There is no degree limit for this result. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT PNP.TriangleSimulation
open LivePairs LiveFork EqualReturn
open scoped Classical
noncomputable section
variable {x u v : Bits}

private theorem symbols (x p : Bits) {r : ℕ} (hr : (pair x p).length+2≤r)
    (z : Fin 5) : ∃ i : ℤ, -(r:ℤ) ≤ i ∧ i ≤ r ∧ symbolAt (pair x p) i=z := by
  have len := doubleBits_length x
  have dim := pair_length x p
  have split : pair x p=doubleBits x++(false::true::p) := by
    simp [pair,delimit,doubleBits,List.append_assoc]
  rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 by omega) with h|h|h|h|h <;> subst z
  · refine ⟨(((doubleBits x).length+1:ℕ):ℤ),by omega,by omega,?_⟩
    have e : (pair x p)[(doubleBits x).length]?=some false := by
      rw [split,List.getElem?_append_right (by omega),Nat.sub_self];rfl
    rw [len] at e
    simp [symbolAt,e]
  · refine ⟨((((doubleBits x).length+1)+1:ℕ):ℤ),by omega,by omega,?_⟩
    have e : (pair x p)[(doubleBits x).length+1]?=some true := by
      rw [split,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];rfl
    rw [len] at e
    simp [symbolAt,e]
  · exact ⟨-1,by omega,by omega,rfl⟩
  · exact ⟨0,by omega,by omega,rfl⟩
  · refine ⟨(((pair x p).length+1:ℕ):ℤ),by omega,by omega,?_⟩;simp [symbolAt]

theorem odd_radius (align : x.length%4=2) (e : u.length=v.length) (b : Bool)
    (t : BinaryTable 2) (r : ℕ) (big : (pair x (pack u++[b])).length+2≤r)
    (odd : r%8=1) :
    apex t.op r (initial t.seed (pair x (pack u++[b]))) =
    apex t.op r (initial t.seed (pair x (pack v++[b]))) := by
  let p := pack u++[b]
  let s := pack v++[b]
  have eq : p.length=s.length := by simp [p,s,size,e]
  have l := pair_length x p
  have m := pair_length x s
  have a := delimit_length x
  change (pair x p).length+2≤r at big
  change apex _ _ (initial _ (pair x p))=apex _ _ (initial _ (pair x s))
  have transfer (i : ℕ) (h : (pair x p)[i]?=(pair x s)[i]?) :
      symbolAt (pair x p) (Int.ofNat (i+1))=symbolAt (pair x s) (Int.ofNat (i+1)) := by
    simp only [symbolAt,h]
  apply Binary.agree _ _ _ (by omega) odd
  · intro z
    constructor
    · rintro ⟨i,_,_,h⟩
      obtain ⟨j,hj,hj',h'⟩ := symbols x s (r:=r) (by omega) (symbolAt (pair x p) i)
      exact ⟨j,hj,hj',(congrArg t.seed h').trans h⟩
    · rintro ⟨i,_,_,h⟩
      obtain ⟨j,hj,hj',h'⟩ := symbols x p big (symbolAt (pair x s) i)
      exact ⟨j,hj,hj',(congrArg t.seed h').trans h⟩
  · intro j hj
    apply congrArg t.seed
    cases j with
    | negSucc _ => rfl
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j =>
        apply transfer
        change (↑(j+1:ℕ):ℤ)≤1 ∨ (r:ℤ)-1≤(↑(j+1:ℕ):ℤ) at hj
        rcases hj with lo|hi
        · rw [pair,pair,List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  intro j hj
  apply congrArg t.seed
  cases j with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      apply transfer
      change (↑(j+1:ℕ):ℤ)%8=7 ∨ (↑(j+1:ℕ):ℤ)%8=1 at hj
      by_cases t : j<(delimit x).length
      · rw [pair,pair,List.getElem?_append_left t,List.getElem?_append_left t]
      rw [pair,pair,List.getElem?_append_right (Nat.le_of_not_gt t),
        List.getElem?_append_right (Nat.le_of_not_gt t)]
      exact local_same u v [b] e (j-(delimit x).length) (by omega) (by omega)

theorem child_probe (align : x.length%4=2) (e : u.length=v.length) (b : Bool)
    (t : BinaryTable 2) (d : ℕ) (hd : 0<d) :
    (Probe.mk d 2 t).answer (pair x (pack u++[b])) =
    (Probe.mk d 2 t).answer (pair x (pack v++[b])) := by
  have l : (pair x (pack v++[b])).length=(pair x (pack u++[b])).length := by simp [size,e]
  let h := (pair x (pack u++[b])).length+2
  have a : h%8=1 := by
    unfold h;rw [pair_length,List.length_append,size,List.length_cons,List.length_nil];omega
  have p : h^d%8=1 := by rw [Nat.pow_mod,a,one_pow];decide
  have q : h≤h^d := by simpa using (Nat.pow_le_pow_right (by unfold h;omega : 0<h) hd)
  simp only [Probe.answer,radius,l]
  exact congrArg Fin.val (odd_radius align e b t _ q p)

theorem visible (align : x.length%4=2) (e : u.length=v.length) :
    exposed 2 (x,pack u) = exposed 2 (x,pack v) := by
  refine Prod.ext (PairedCone.same _ _ _ (alternate e)) ?_
  funext b
  change (inventory 2).map (fun c => c.answer (pair x (pack u++[b]))) =
    (inventory 2).map (fun c => c.answer (pair x (pack v++[b])))
  apply List.map_congr_left
  rintro ⟨d,m,t⟩ hm
  obtain ⟨⟨hd,_⟩,hm1,hm2⟩ := mem_inventory.mp hm
  change 0<m at hm1
  change m≤2 at hm2
  rcases (show m=1 ∨ m=2 by omega) with h|h
  · subst m;exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) (_ : Fin 1))
  subst m;exact child_probe align e b t d hd
end
end KnotRoundTrip.Next.Ports
