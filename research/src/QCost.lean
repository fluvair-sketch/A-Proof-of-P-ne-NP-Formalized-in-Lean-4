import MPrefix
import DSource

/-! A weighted Kraft inequality when all collisions, including proper
prefix collisions, are allowed. An endpoint of the full code tree belongs
to a clique. The charge at a codeword is the reciprocal of its closed
neighborhood size. Integer arithmetic clears all denominators. -/
namespace KnotRoundTrip.Next.Inside.Coding
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {s L : ℕ}

def comparable (f : A → List (Fin s)) (x y : A) := f x <+: f y ∨ f y <+: f x
def near (f : A → List (Fin s)) (x : A) := univ.filter (comparable f x)
def degree (f : A → List (Fin s)) (x : A) := (near f x).card
def credit (f : A → List (Fin s)) (x : A) := bank A/degree f x
def entries (f : A → List (Fin s)) := ∑ x, degree f x
def spent (f : A → List (Fin s)) := ∑ x, (f x).length

theorem paid (f : A → List (Fin s)) (x : A) : degree f x*credit f x=bank A := by
  have p : 0<degree f x :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ x,Or.inl List.prefix_rfl⟩⟩
  exact Nat.mul_div_cancel' (Nat.dvd_factorial p (card_le_univ _))

def branch (f : A → List (Fin s)) (w : Fin L → Fin s) :=
  univ.filter fun x => f x <+: List.ofFn w
def extensions (f : A → List (Fin s)) (x : A) (L : ℕ) :=
  univ.filter fun w : Fin L → Fin s => f x <+: List.ofFn w

theorem below (f : A → List (Fin s)) (w : Fin L → Fin s) :
    (∑ x∈branch f w, credit f x) ≤ bank A := by
  let U := branch f w
  have funded (x) (h : x∈U) : U.card*credit f x≤bank A := by
    have sub : U⊆near f x := by
      intro y m
      exact mem_filter.mpr ⟨mem_univ _,List.prefix_or_prefix_of_prefix
        (mem_filter.mp h).2 (mem_filter.mp m).2⟩
    exact (Nat.mul_le_mul_right (credit f x) (card_le_card sub)).trans_eq (paid _ _)
  rcases U.eq_empty_or_nonempty with eq|ne
  · change (∑ x∈U, credit f x) ≤ _
    rw [eq,sum_empty];exact Nat.zero_le _
  have z := sum_le_sum funded
  rw [←mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at z
  exact Nat.le_of_mul_le_mul_left z (card_pos.mpr ne)

theorem extend_count (f : A → List (Fin s)) (x : A) (h : (f x).length≤L) :
    s^(L-(f x).length) ≤ (extensions f x L).card := by
  let Tail := Fin (L-(f x).length) → Fin s
  let vec (u : Tail) := f x ++ List.ofFn u
  have len (u : Tail) : (vec u).length=L := by
    simp only [vec,List.length_append,List.length_ofFn,Nat.add_sub_of_le h]
  let key (u : Tail) (j : Fin L) := (vec u)[j.val]'(by rw [len];exact j.isLt)
  have recover (u : Tail) : List.ofFn (key u)=vec u := by
    refine List.ext_getElem (by rw [List.length_ofFn,len]) ?_
    intro i _ _;rw [List.getElem_ofFn]
  let g : Tail → ↥(extensions f x L) := fun u =>
    ⟨key u,mem_filter.mpr ⟨mem_univ _,by rw [recover];exact List.prefix_append _ _⟩⟩
  have inject : Function.Injective g := by
    intro u v e
    have eq : key u=key v := congrArg Subtype.val e
    have t : vec u=vec v := by rw [←recover,←recover,eq]
    exact List.ofFn_injective (List.append_cancel_left t)
  have c := Fintype.card_le_of_injective _ inject
  simpa only [Tail,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using c

theorem weighted_kraft (f : A → List (Fin s)) (L : ℕ) (big : ∀ x,(f x).length≤L) :
    (∑ x, credit f x*s^(L-(f x).length)) ≤ bank A*s^L := by
  calc
    _ ≤ ∑ x, credit f x*(extensions f x L).card :=
      sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (extend_count f x (big x)))
    _ = ∑ x, ∑ w : Fin L → Fin s, if f x <+: List.ofFn w then credit f x else 0 := by
      apply sum_congr rfl;intro x _
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm];rfl
    _ = ∑ w : Fin L → Fin s, ∑ x∈branch f w, credit f x := by
      rw [sum_comm]
      simp only [branch,sum_filter]
    _ ≤ ∑ _ : Fin L → Fin s, bank A := sum_le_sum (fun w _ => below f w)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_id,mul_comm]

end
end KnotRoundTrip.Next.Inside.Coding
