import Std

namespace Weave.SharedFaces

abbrev V := Bool × Bool × Bool

def zero : V := (false, false, false)

def vxor (x y : V) : V :=
  (Bool.xor x.1 y.1, Bool.xor x.2.1 y.2.1, Bool.xor x.2.2 y.2.2)

def sum4 (a b c d : V) : V := vxor a (vxor b (vxor c d))

def total : List V → V
  | [] => zero
  | x :: xs => vxor x (total xs)

def all8 : List V :=
  [(false, false, false), (false, false, true),
   (false, true, false),  (false, true, true),
   (true, false, false),  (true, false, true),
   (true, true, false),   (true, true, true)]

private theorem bit_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private theorem bit_cancel (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem bit_swap (a b c : Bool) :
    Bool.xor a (Bool.xor b c) = Bool.xor b (Bool.xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem vxor_comm (x y : V) : vxor x y = vxor y x :=
  Prod.ext (bit_comm x.1 y.1)
    (Prod.ext (bit_comm x.2.1 y.2.1) (bit_comm x.2.2 y.2.2))

private theorem cancel (x y : V) : vxor x (vxor x y) = y :=
  Prod.ext (bit_cancel x.1 y.1)
    (Prod.ext (bit_cancel x.2.1 y.2.1) (bit_cancel x.2.2 y.2.2))

private theorem vxor_swap (x y z : V) :
    vxor x (vxor y z) = vxor y (vxor x z) :=
  Prod.ext (bit_swap x.1 y.1 z.1)
    (Prod.ext (bit_swap x.2.1 y.2.1 z.2.1) (bit_swap x.2.2 y.2.2 z.2.2))

private theorem vxor_zero (x : V) : vxor x zero = x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem drop_left {x y z : V} (h : vxor x y = vxor x z) : y = z := by
  have e := congrArg (vxor x) h
  rw [cancel, cancel] at e
  exact e

private theorem eq_of_zero {x y : V} (h : vxor x y = zero) : y = x := by
  calc
    y = vxor x (vxor x y) := (cancel x y).symm
    _ = x := by rw [h, vxor_zero]

theorem total_perm {l r : List V} (h : List.Perm l r) : total l = total r := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (vxor x) ih
  | swap x y l =>
    simp only [total]
    exact vxor_swap _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_four (a b c d : V) : total [a,b,c,d] = sum4 a b c d := by
  simp only [total, sum4, vxor_zero]

theorem total_all8 : total all8 = zero := by rfl

/-- Cancel the common prefix of the eight-value and four-value sums. -/
theorem complement_zero {a b c d p q r s : V}
    (ht : total [a,b,c,d,p,q,r,s] = zero) (hS : sum4 a b c d = zero) :
    sum4 p q r s = zero := by
  have h : total [a,b,c,d,p,q,r,s] = total [a,b,c,d] :=
    ht.trans ((total_four a b c d).trans hS).symm
  simp only [total] at h
  have h' := drop_left (drop_left (drop_left (drop_left h)))
  rw [vxor_zero s] at h'
  exact h'

private theorem fourth {p q r s : V} (h : sum4 p q r s = zero) :
    vxor p (vxor q r) = s := by
  apply eq_of_zero
  rw [vxor_swap s p, vxor_swap s q, vxor_comm s r]
  exact h

/-- Translation by the XOR of the first pair swaps each of the two pairs. -/
private theorem pair_mem {p q r s z : V} (h : sum4 p q r s = zero)
    (hz : z ∈ [p,q,r,s]) : vxor p (vxor q z) ∈ [p,q,r,s] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with hz | hz | hz | hz <;> subst z
  · rw [vxor_comm q p, cancel]
    simp
  · rw [vxor_swap p q, vxor_comm p q, cancel]
    simp
  · rw [fourth h]
    simp
  · have h' : sum4 p q s r = zero := by
      unfold sum4
      rw [vxor_comm s r]
      exact h
    rw [fourth h']
    simp

private theorem pair_mem_perm {l : List V} {p q r s z : V}
    (ht : total l = zero) (hp : List.Perm l [p,q,r,s]) (hz : z ∈ l) :
    vxor p (vxor q z) ∈ l := by
  have h : sum4 p q r s = zero := by
    rw [← total_four, ← total_perm hp]
    exact ht
  exact hp.mem_iff.mpr (pair_mem h (hp.mem_iff.mp hz))

private theorem centered {p q r s y z : V} (h : sum4 p q r s = zero)
    (hy : y ∈ [p,q,r,s]) (hz : z ∈ [p,q,r,s]) :
    vxor p (vxor y z) ∈ [p,q,r,s] := by
  have ht := (total_four p q r s).trans h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with hy | hy | hy | hy <;> subst y
  · rw [cancel]
    exact hz
  · exact pair_mem h hz
  · have hp : List.Perm [p,q,r,s] [p,r,q,s] := .cons p (.swap _ _ _)
    exact pair_mem_perm ht hp hz
  · have hp : List.Perm [p,q,r,s] [p,q,s,r] := .cons p (.cons q (.swap _ _ _))
    have hp' : List.Perm [p,q,s,r] [p,s,q,r] := .cons p (.swap _ _ _)
    exact pair_mem_perm ht (hp.trans hp') hz

/-- A zero-sum four-entry row is closed under ternary XOR, even with repetition. -/
theorem xor3_mem {p q r s e f g : V} (h : sum4 p q r s = zero)
    (he : e ∈ [p,q,r,s]) (hf : f ∈ [p,q,r,s]) (hg : g ∈ [p,q,r,s]) :
    vxor e (vxor f g) ∈ [p,q,r,s] := by
  have h' := centered h he (centered h hf hg)
  rw [vxor_swap p e, cancel] at h'
  exact h'

/-- The lower-level interface needs no distinctness among the three selected values. -/
theorem force_of_complement {a b c d p q r s e f g : V}
    (ht : total [a,b,c,d,p,q,r,s] = zero) (ha : a ∉ [p,q,r,s])
    (he : e ∈ [p,q,r,s]) (hf : f ∈ [p,q,r,s]) (hg : g ∈ [p,q,r,s]) :
    (sum4 a b c d, sum4 a e f g) ≠ (zero, zero) := by
  intro h
  have hS : sum4 a b c d = zero := congrArg Prod.fst h
  have hR : sum4 a e f g = zero := congrArg Prod.snd h
  have hm := xor3_mem (complement_zero ht hS) he hf hg
  have h' : vxor e (vxor f g) = a := eq_of_zero hR
  rw [h'] at hm
  exact ha hm

private theorem all8_nodup : all8.Nodup := by decide

private theorem take_head {v : V} {xs : List V} (hv : v ∈ xs) :
    ∃ ys : List V, xs.Perm (v :: ys) := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with h | h
    · subst x
      exact ⟨xs, List.Perm.refl _⟩
    · obtain ⟨ys, hp⟩ := ih h
      exact ⟨x :: ys, (List.Perm.cons x hp).trans (.swap _ _ _)⟩

private theorem perm_of_cover {xs ys : List V} (hn : ys.Nodup)
    (hlen : xs.length = ys.length) (hm : ∀ v, v ∈ ys → v ∈ xs) : xs.Perm ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => simp at hlen
  | cons y ys ih =>
    obtain ⟨zs, hp⟩ := take_head (hm y (by simp))
    have hlen' : zs.length = ys.length := Nat.succ.inj (hp.length_eq.symm.trans hlen)
    have hn' := List.nodup_cons.mp hn
    have hm' : ∀ v, v ∈ ys → v ∈ zs := by
      intro v hv
      have h := hp.mem_iff.mp (hm v (List.mem_cons.mpr (.inr hv)))
      rcases List.mem_cons.mp h with heq | hmem
      · subst v
        exact False.elim (hn'.1 hv)
      · exact hmem
    exact hp.trans (.cons y (ih (xs := zs) hn'.2 hlen' hm'))

/-- A length-eight kernel output covering every three-bit slot is a permutation. -/
theorem perm_all8_of_mem {xs : List V} (hlen : xs.length = 8)
    (hm : ∀ v : V, v ∈ xs) : xs.Perm all8 :=
  perm_of_cover all8_nodup hlen (fun v _ => hm v)

/-- The reverse bridge: each slot is occupied exactly once. -/
theorem count_eq_one {xs : List V} (h : xs.Perm all8) (v : V) : xs.count v = 1 := by
  have heq : xs.count v = all8.count v := by
    apply List.Perm.count_eq
    exact h
  rw [heq]
  rcases v with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem other_head_mem {a b c d p q r s f i j k : V}
    (hp : List.Perm [a,b,c,d,p,q,r,s] all8)
    (hf : List.Perm [a,b,c,d,f,i,j,k] all8) : f ∈ [p,q,r,s] := by
  have h := hf.trans hp.symm
  have h' : List.Perm [f,i,j,k] [p,q,r,s] := h.cons_inv.cons_inv.cons_inv.cons_inv
  exact h'.mem_iff.mp (by simp)

/-- Each cube is a permutation of the three-bit values. The shared face is
`[a,b,c,d]`; the transverse face takes the first value from each row. -/
theorem three_cubes {a b c d e e₁ e₂ e₃ f f₁ f₂ f₃ g g₁ g₂ g₃ : V}
    (he : List.Perm [a,b,c,d,e,e₁,e₂,e₃] all8)
    (hf : List.Perm [a,b,c,d,f,f₁,f₂,f₃] all8)
    (hg : List.Perm [a,b,c,d,g,g₁,g₂,g₃] all8) :
    (sum4 a b c d, sum4 a e f g) ≠ (zero, zero) := by
  have hn : [a,b,c,d,e,e₁,e₂,e₃].Nodup := he.nodup_iff.mpr all8_nodup
  have ha : a ∉ [e,e₁,e₂,e₃] := by
    intro h
    apply (List.nodup_cons.mp hn).1
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr h)))))
  exact force_of_complement ((total_perm he).trans total_all8) ha
    (show e ∈ [e,e₁,e₂,e₃] by simp) (other_head_mem he hf) (other_head_mem he hg)

end Weave.SharedFaces
