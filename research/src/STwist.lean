import SCode

/-! The off position is σ₁ σ₁⁻¹ and the on position is σ₁ σ₁.
Their named over/under contacts differ only at the second crossing. -/
namespace KnotRoundTrip.Next.Universal.Switch
open KnotRoundTrip.Next.Universal.Small (Shade Tuple flux data)
open Strand (hit run Path)
open Frame (joins)
open scoped Classical
noncomputable section
variable {I : Type}

def twist (s : Bool) : Path (Name I) :=
  [if s then (.inl 1,.inl 0) else (.inl 0,.inl 1),(.inl 0,.inl 1)]
def after (s : Bool) (u : Tuple I) := run (twist s) u
def reference (u : Tuple I) : Frame.Ref := fun j => data u (.inl j)

theorem out (u : Tuple I) (s : Bool) (a : I) :
    data (after s u) (.inr a)=data u (.inr a) := by
  cases s <;> simp [data,after,twist,hit]

theorem atRef (u : Tuple I) (s : Bool) :
    reference (after s u)=turned (reference u) s := by
  funext i
  cases s
  · rw [after,twist,ite_eq_right Bool.false_ne_true,Strand.cons,Strand.cons,Strand.nil,Strand.cancel]
    rfl
  by_cases a : i=0
  · subst i
    simp [reference,after,data,twist,hit,Small.op,Small.tracks,turned]
  by_cases b : i=1
  · subst i
    simp [reference,after,data,twist,hit,Small.op,Small.tracks,turned]
  simp [reference,after,data,twist,hit,turned,a,b]

theorem all_run {J : Type} (u : Strand.Row J) (w : Path J) {a : S}
    (p : ∀ i, joins a (flux (u i))) : ∀ i, joins a (flux (run w u i)) := by
  induction w with
  | nil => exact p
  | cons c w ih =>
    intro i
    rw [Strand.cons,hit]
    split
    · rw [Small.op,Small.tracks]
      apply (Frame.fix _ _).mp
      rw [sd,(Frame.fix _ _).mpr (ih c.1),(Frame.fix _ _).mpr (ih i)]
    exact ih i

theorem unchanged (u : Tuple I) (s : Bool) (a : S) :
    (∀ i, joins a (data (after s u) i)) ↔ (∀ i, joins a (data u i)) := by
  constructor
  · intro h
    have t := all_run (after s u) (twist s).reverse h
    rw [after,Strand.reverse] at t
    exact t
  exact all_run _ _

def desired (s : Bool) (l h : I → Bool) (i : I) := choice (if s then h i else l i)
def label (l h : I → Bool) (v : Tuple I) (i : I) := value (reference v) (select (l i) (h i))

def pinned (u : Tuple I) (r : I → S) :=
  ∀ i j, joins (data u (.inr i)*r i) (data u j)

def pass (r : Frame.Ref) :=
  ∀ j, joins (Small.instruction r j).1 (Small.instruction r j).2

theorem alternatives {u : Tuple I} (h : pass (reference u)) :
    Frame.quiet (reference u) ∨ ∃ p : S, ∀ i, reference u i=conj p (ref i) := by
  let t : Tuple Empty := Sum.elim (fun j => u (.inl j)) Empty.elim
  let none : Empty → Fin 5 := Empty.elim
  have e : Small.Checks none t := by
    rintro (j|⟨i,_⟩)
    · exact h j
    cases i
  rcases Small.mixed e with q|⟨p,hp⟩
  · exact .inl fun a b => q (.inl a) (.inl b)
  right
  have g := (congrArg data hp).trans (Small.values none p)
  exact ⟨p,fun j => congrFun g (.inl j)⟩

theorem background {u : Tuple I} {v : I → S}
    (q : Frame.quiet (reference u))
    (h : ∀ p : S, (∀ j, joins p (reference u j)) → ∀ i, joins p (v i)) :
    pinned u v ↔ Small.Quiet u := by
  constructor
  · intro yes
    have right (a : I) (j : Fin 5) : joins (data u (.inr a)) (reference u j) :=
      Frame.cancel (yes a (.inl j)) (Frame.symm (h _ (q j) a))
    rintro (a|b) (c|d)
    · exact q _ _
    · exact Frame.symm (right _ _)
    · exact right _ _
    exact Frame.cancel (yes _ _) (Frame.symm (h _ (right d) b))
  intro y i j
  exact Frame.prod (y _ _) (Frame.symm (h _ (fun a => y j (.inl a)) i))

def success (l h : I → Bool) (s : Bool) (u : Tuple I) :=
  pass (reference u) ∧ pinned (after s u) (label l h (after s u))

theorem equivalent (l h : I → Bool) (s : Bool) (u : Tuple I) :
    success l h s u ↔ Small.Checks (desired s l h) u := by
  let key := fun i => reference u (desired s l h i)
  have same : Small.Checks (desired s l h) u ↔ pass (reference u) ∧ pinned u key := by
    constructor
    · intro t;exact ⟨fun j => t (.inl j),fun i j => t (.inr (i,j))⟩
    rintro ⟨a,b⟩ (j|⟨i,j⟩)
    · exact a j
    exact b i j
  have alter : pinned (after s u) (label l h (after s u)) ↔ pinned u (label l h (after s u)) := by
    apply forall_congr'
    intro i
    rw [out]
    exact unchanged _ _ _
  rw [same,success,alter]
  apply and_congr_right
  intro a
  rcases alternatives a with q|⟨p,g⟩
  · have v : reference (after s u)=reference u := by
      rw [atRef]
      funext j
      unfold turned
      rw [(Frame.fix _ _).mpr (q 0 1),(Frame.fix _ _).mpr (q 1 0)]
      split_ifs <;> subst_vars <;> rfl
    rw [background q (v:=key) (fun _ r i => r _)]
    apply background q
    intro w r i
    rw [label,v];exact fixed r _
  have labels : label l h (after s u)=key := by
    funext i
    rw [label,atRef]
    exact intended p g s _ _
  rw [labels]
end
end KnotRoundTrip.Next.Universal.Switch
