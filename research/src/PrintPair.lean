import PrintUnbounded

/-! Identical length populations and the very same decision language.
One presentation makes its target available in relative P, while
another presentation of those lengths defeats every polynomial
oracle machine. They have identical power on ordinary PH. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open Tally (ones)
open OracleControl (det nondet)
variable {R S T : Language}

def slice (R : Language) (n : ℕ) := {x∈R | x.length=n}

theorem slice_info {R : Language} (p : thin R) (n : ℕ) :
    (slice R n).ncard=if containsLength R n then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨w,t,a⟩ := h
    have e : slice R n=({w} : Set W) := by
      ext x
      exact ⟨fun u => p x u.1 w t (u.2.trans a.symm),
        fun g => (show x=w from g).symm ▸ (show w∈slice R n from ⟨t,a⟩)⟩
    rw [e,Set.ncard_singleton]
  rename_i h
  have e : slice R n=∅ := Set.eq_empty_of_forall_notMem (fun x r => h ⟨x,r.1,r.2⟩)
  rw [e,Set.ncard_empty]

theorem cardinal (p : thin R) (n : ℕ) :
    (slice R n).ncard=(slice (folded R) n).ncard ∧ (slice R n).ncard≤1 := by
  rw [slice_info p,slice_info (narrow _),counts]
  split <;> simp

theorem pullback (h : S⊆folded R) (p : S.Infinite) :
    ∃ H⊆R, H.Infinite ∧ folded H=S := by
  let H : Language := {w∈R | ones w.length∈S}
  have e : folded H=S := by
    ext x
    constructor
    · rintro ⟨w,v,rfl⟩;exact v.2
    intro u
    obtain ⟨w,t,rfl⟩ := h u
    exact ⟨w,⟨t,u⟩,rfl⟩
  exact ⟨H,fun _ t => t.1,fun f => p (e ▸ f.image (fun w : W => ones w.length)),e⟩

def oldTests (A : Language) :=
  (∀ L∈PH, Sparse.survives L A) ∧ det (oracle A) ∩ NP=P

structure Pairing (A : Language) : Prop where
  tall : folded A⊆Tally.unary
  infinite : (folded A).Infinite
  narrow : thin A ∧ thin (folded A)
  sizes : ∀ n, (slice A n).ncard=(slice (folded A) n).ncard ∧ (slice A n).ncard≤1
  language : target A=target (folded A)
  old : oldTests A ∧ oldTests (folded A)
  one : target A∈det (oracle (folded A))
  two : target A∈nondet (oracle A) ∧ target A∉det (oracle A) ∧ defeatsAll A
  beyond : target A∉PH

theorem small {A H : Language} (p : A⊆H) : Sparse.small A H :=
  ⟨0,fun _ h _ => p h⟩

theorem same_counts (p : ¬listed R) :
    ∃ H⊆R, H.Infinite ∧ ∀ A⊆H, A.Infinite → Pairing A := by
  obtain ⟨B,u,t,d,z⟩ := produce p
  obtain ⟨X,f,y,k⟩ := Sparse.entire_hierarchy _ t
  obtain ⟨Y,h,q,v⟩ := Sparse.entire_hierarchy _ (enlarged y)
  obtain ⟨H,r,b,eq⟩ := pullback h q
  refine ⟨H,r.trans (f.trans u),b,fun A a l => ?_⟩
  have s := a.trans (r.trans f)
  have u1 := k _ (small (a.trans r))
  have u2 := v (folded A) (small (eq ▸ Set.image_mono a))
  have n : thin A := fun i e j m => d i (s e) j (s m)
  have c : target A∈det (oracle (folded A)) := by
    rw [identical A]
    exact cheap unary_listed (tally A)
  have m := z A l (small s)
  refine ⟨tally _,enlarged l,⟨n,narrow _⟩,cardinal n,identical _,⟨u1,u2⟩,
    c,⟨positive _,m.2,m.1⟩,?_⟩
  intro h
  exact m.2 (Sparse.ignore ((u2.1 _ h).1.mp c) _)

theorem concrete : ∃ H : Language, H.Infinite ∧ ∀ A⊆H, A.Infinite → Pairing A := by
  obtain ⟨H,_,p,t⟩ := same_counts full
  exact ⟨H,p,t⟩

end
end KnotRoundTrip.Next.Printability
