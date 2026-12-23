import SparseWord

/-! Fixed finite products, case analysis and variable-width
bit strings with individually computable bits. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

variable {X J : Type} {e : X → W}

def fields (l : List J) (w : J → W) : W := l.foldr (fun i t => pair (w i) t) []
def bundle [Fintype J] := fields (Finset.univ : Finset J).toList

theorem construct {f : X → J → W} (p : ∀ i, emits e (fun x => f x i)) (l : List J) :
    emits e (fun x => fields l (f x)) := by
  induction l with
  | nil => exact emits.const _ []
  | cons i l ih => exact (p i).pair ih

theorem unpack {f : X → J → W} {l : List J} (q : emits e (fun x => fields l (f x)))
    {i : J} (h : i∈l) : emits e (fun x => f x i) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    change emits e (fun x => pair (f x j) (fields l (f x))) at q
    rcases List.mem_cons.mp h with rfl|m
    · exact q.left
    exact ih q.right m

theorem pack [Fintype J] {f : X → J → W} (p : ∀ i, emits e (fun x => f x i)) :
    emits e (fun x => bundle (f x)) := construct p _

theorem part [Fintype J] {f : X → J → W} (q : emits e (fun x => bundle (f x))) (i : J) :
    emits e (fun x => f x i) := unpack q (Finset.mem_toList.mpr (Finset.mem_univ _))

theorem fields_width {w : J → W} (l : List J) {d : ℕ} (p : ∀ i, (w i).length≤d) :
    (fields l w).length≤l.length*(2*d+2) := by
  induction l with
  | nil => simp [fields]
  | cons i l ih =>
    change (pair (w i) (fields l w)).length≤_
    rw [pair_length,List.length_cons,Nat.add_mul l.length 1,Nat.one_mul];have := p i;omega

theorem bundle_width [Fintype J] {w : J → W} {d : ℕ} (p : ∀ i, (w i).length≤d) :
    (bundle w).length≤Fintype.card J*(2*d+2) := by
  simpa only [bundle,Finset.length_toList,Finset.card_univ] using
    fields_width (Finset.univ : Finset J).toList p

theorem switch [Fintype J] {k : X → J} (p : ∀ i, reads e (fun x => k x=i))
    {g : J → X → W} (q : ∀ i, emits e (g i)) :
    emits e (fun x => g (k x) x) := by
  have aux (l : List J) : ∃ f, emits e f ∧ ∀ x, k x∈l → f x=g (k x) x := by
    induction l with
    | nil => exact ⟨_,emits.const _ [],by simp⟩
    | cons i l ih =>
      obtain ⟨f,u,t⟩ := ih
      refine ⟨_,(p i).ite (q i) u,fun x a => ?_⟩
      by_cases h : k x=i
      · simp [h]
      rw [ite_eq_right h]
      exact t _ ((List.mem_cons.mp a).resolve_left h)
  obtain ⟨f,u,t⟩ := aux (Finset.univ : Finset J).toList
  exact u.of_eq fun _ => t _ (Finset.mem_toList.mpr (Finset.mem_univ _))

theorem every [Fintype J] {p : J → X → Prop} (h : ∀ i, reads e (p i)) :
    reads e (fun x => ∀ i, p i x) := by
  have r (l : List J) : reads e (fun x => ∀ i∈l, p i x) := by
    induction l with
    | nil => exact (reads.triv _ True).iff fun x => by simp
    | cons i l ih => exact ((h i).both ih).iff fun x => by simp
  exact (r (Finset.univ : Finset J).toList).iff fun x => by simp

def ext (e : X → W) (x : X × ℕ) := pair (e x.1) (rule x.2)
theorem emits.up {f : X → W} (q : emits e f) :
    emits (ext e) (fun x => f x.1) := by
  obtain ⟨_,t,r⟩ := q
  exact ⟨_,mem_FP_comp pairFst_mem_FP t,fun x => by simp only [ext,Function.comp_apply,pairFst_pair,r]⟩
theorem counts.up {n : X → ℕ} (q : counts e n) :
    counts (ext e) (fun x => n x.1) := from_rule q.emit.up

theorem idx (e : X → W) : counts (ext e) Prod.snd :=
  ⟨_,UnaryFn.index,fun x => by simp [ext,rule]⟩

def word (n : ℕ) (p : ℕ → Prop) := (List.range n).map (fun j => decide (p j))

theorem writes {m : X → ℕ} {p : X → ℕ → Prop} (n : counts e m)
    (r : reads (ext e) (fun x => p x.1 x.2)) :
    emits e (fun x => word (m x) (p x)) := by
  obtain ⟨u,h,t⟩ := n
  obtain ⟨d,f,v⟩ := r
  let a := fun z j => decide (d (pair z (rule j)))
  have g : (fun z => (List.range (u z)).map (a z))∈FP := by
    apply bitwise_mem_FP h.mem_FP f.flag_mem_FP
    intro z i
    rfl
  refine ⟨_,g,fun x => ?_⟩
  change (List.range (u (e x))).map (a (e x))=word (m x) (p x)
  rw [t]
  exact congrArg (fun q => (List.range (m x)).map q) (funext fun j =>
    decide_eq_decide.mpr (v (x,j)))

theorem word_at {i n : ℕ} {p : ℕ → Prop} (h : i<n) :
    Assignment.get (word n p) i=true ↔ p i := by
  simp [word,Assignment.get,h]

end
end KnotRoundTrip.Next.Sparse
