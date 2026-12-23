import USwaps

/-! Twelve balanced tests on five active strands. The cubic test is
imposed inside a commutator, so each strand has net exponent zero. -/
namespace KnotRoundTrip.Next.Universal.Frame
abbrev Ref := Fin 5 → S

structure Valid (r : Ref) : Prop where
  tag : ∀ i, Active (r i)
  f02 : joins (r 0) (r 2)
  f03 : joins (r 0) (r 3)
  f04 : joins (r 0) (r 4)
  f13 : joins (r 1) (r 3)
  f14 : joins (r 1) (r 4)
  f24 : joins (r 2) (r 4)
  a : joins (r 0) ((r 1*r 2)^3)
  b : joins (r 2) ((r 1*r 0)^3)
  c : joins (r 1) ((r 2*r 3)^3)
  d : joins (r 3) ((r 2*r 1)^3)
  e : joins (r 2) ((r 3*r 4)^3)
  f : joins (r 4) ((r 3*r 2)^3)

def quiet (r : Ref) := ∀ i j, joins (r i) (r j)
def loud (r : Ref) := ¬joins (r 0) (r 1) ∧ ¬joins (r 1) (r 2) ∧
  ¬joins (r 2) (r 3) ∧ ¬joins (r 3) (r 4)

variable {r : Ref}
theorem alternatives (v : Valid r) : quiet r ∨ loud r := by
  by_cases n : joins (r 0) (r 1)
  · have n1 := symm (propagate (v.tag _) (v.tag _) (symm v.f02) v.b (symm n))
    have n2 := symm (propagate (v.tag _) (v.tag _) (symm v.f13) v.d (symm n1))
    have n3 := symm (propagate (v.tag _) (v.tag _) (symm v.f24) v.f (symm n2))
    left
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact self _ | exact n | exact n1 | exact n2 | exact n3 |
        exact v.f02 | exact v.f03 | exact v.f04 | exact v.f13 | exact v.f14 | exact v.f24 |
        exact symm n | exact symm n1 | exact symm n2 | exact symm n3 |
        exact symm v.f02 | exact symm v.f03 | exact symm v.f04 |
        exact symm v.f13 | exact symm v.f14 | exact symm v.f24
  have n1 := mt (propagate (v.tag _) (v.tag _) v.f02 v.a) n
  have n2 := mt (propagate (v.tag _) (v.tag _) v.f13 v.c) n1
  have n3 := mt (propagate (v.tag _) (v.tag _) v.f24 v.e) n2
  exact .inr ⟨n,n1,n2,n3⟩

def line (a b c d e f : V) : V → V
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

theorem perm (v : Valid r) (g : loud r) : ∃ p : S, ∀ j, r j=conj p (ref j) := by
  obtain ⟨h0,h1,h2,h3⟩ := g
  have n02 : r 0≠r 2 := fun x => h2 (x ▸ v.f03)
  have n03 : r 0≠r 3 := fun x => h0 (symm (x.symm ▸ v.f13))
  have n04 : r 0≠r 4 := fun x => h0 (symm (x.symm ▸ v.f14))
  have n13 : r 1≠r 3 := fun x => h0 (x.symm ▸ v.f03)
  have n24 : r 2≠r 4 := fun x => h1 (x.symm ▸ v.f14)
  obtain ⟨a,b,c,ab,ac,bc,u0,u1⟩ := start (v.tag _) (v.tag _) h0
  have d02 := v.f02
  rw [u0] at d02 n02
  rw [u1] at h1
  obtain ⟨d,ad,bd,cd,u2⟩ := more ab (v.tag _) d02 n02 h1
  have d13 := v.f13
  rw [u1] at d13 n13
  rw [u2] at h2
  obtain ⟨e,be,ce,de,u3⟩ := more bc (v.tag _) d13 n13 h2
  have d24 := v.f24
  rw [u2] at d24 n24
  rw [u3] at h3
  obtain ⟨f,cf,df,ef,u4⟩ := more cd (v.tag _) d24 n24 h3
  have d03 := v.f03
  have d04 := v.f04
  rw [u0,u3] at d03 n03
  rw [u0,u4] at d04 n04
  have ae := (split ab de d03 n03).2.1
  have af := (split ab ef d04 n04).2.1
  have bf := (split ab ef d04 n04).2.2.2
  have inj : Function.Injective (line a b c d e f) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first | rfl | exfalso
    all_goals first
      | exact ab h | exact ab h.symm
      | exact ac h | exact ac h.symm
      | exact ad h | exact ad h.symm
      | exact ae h | exact ae h.symm
      | exact af h | exact af h.symm
      | exact bc h | exact bc h.symm
      | exact bd h | exact bd h.symm
      | exact be h | exact be h.symm
      | exact bf h | exact bf h.symm
      | exact cd h | exact cd h.symm
      | exact ce h | exact ce h.symm
      | exact cf h | exact cf h.symm
      | exact de h | exact de h.symm
      | exact df h | exact df h.symm
      | exact ef h | exact ef h.symm
  let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  refine ⟨p,fun i => ?_⟩
  rw [ref,mapped]
  fin_cases i
  · exact u0
  · exact u1
  · exact u2
  · exact u3
  · exact u4

theorem normal (v : Valid r) : quiet r ∨ ∃ p : S, ∀ j, r j=conj p (ref j) :=
  (alternatives v).imp_right (perm v)

theorem reference : Valid ref := by
  have root (x y : S) : (∀ i : V, x (y i)=y (x i)) → joins x y := fun h => Equiv.ext h
  constructor
  · intro j;exact ⟨⟨j.val,by omega⟩,⟨j.val+1,by omega⟩,by intro h; have l := congrArg Fin.val h;simp at l,rfl⟩
  all_goals apply root;decide +kernel

theorem not_quiet : ¬quiet ref :=
  fun h => touch (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide) (h 0 1)

end KnotRoundTrip.Next.Universal.Frame
