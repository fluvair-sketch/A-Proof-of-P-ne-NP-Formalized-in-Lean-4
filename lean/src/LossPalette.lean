import AfterReceipt

/-! # Real first losses force a complete palette on a single root

The table decides only the current deletion. The report may see every
preceding action and the entire source. We do not attach the table or the
pending action to the argument that generates that same action.
-/
namespace LossPalette
open scoped Classical
noncomputable section
variable {C I X : Type}

/-- The entry occurring on a path before its next suppression. -/
structure Node (C I : Type) where
  color : C
  alive : I → Prop
  outside : Prop

def sole (x : Node C I) (i : I) := ¬ x.outside ∧ ∀ j, x.alive j ↔ j=i

def good (x : Node C I) := x.outside ∨ ∃ j, x.alive j

def after (x : Node C I) (i : I) := x.outside ∨ ∃ j, j≠i ∧ x.alive j

theorem death (x : Node C I) (i : I) : good x ∧ ¬after x i ↔ sole x i := by
  constructor
  · rintro ⟨start,lost⟩
    have no : ¬ x.outside := fun e => lost (Or.inl e)
    have only : ∀ j, x.alive j → j=i := fun j h => by
      by_contra bad;exact lost (Or.inr ⟨j,bad,h⟩)
    obtain ⟨k,hk⟩ := start.resolve_left no
    exact ⟨no,fun j => ⟨only j,fun e => (e.symm ▸ ((only k hk) ▸ hk : x.alive i))⟩⟩
  · rintro ⟨out,live⟩
    refine ⟨Or.inr ⟨i,(live i).mpr rfl⟩,?_⟩
    rintro (yes|⟨j,d,h⟩)
    · exact out yes
    · exact d ((live j).mp h)

/-- Every strategy may have its own losing color; nonetheless one color
must carry every action. No finiteness or independence assumption on
loss selection. The witnesses retain their full strategy. -/
theorem all_choices (seen : (C → I) → C) :
    ∃ c, ∀ i : I, ∃ d : C → I, seen d = c ∧ d c = i := by
  by_contra! h
  choose avoid havoid using h
  exact havoid (seen avoid) avoid rfl rfl

/-- A path remembers the exact *ordered* pre-action states visited by a
single strategy. This also covers score changes caused by the transcript. -/
structure Run (C I X : Type) where
  showNode : X → Node C I
  trace : (C → I) → ℕ → X
  live : (C → I) → ℕ → Prop
  last : (C → I) → ℕ
  wins : (C → I) → Prop
  root : ∀ d, live d 0
  end_ok : ∀ d, live d (last d) → wins d
  before : ∀ d t, t < last d → live d t → good (showNode (trace d t))
  preserves : ∀ d t, t < last d → after (showNode (trace d t))
    (d (showNode (trace d t)).color) → live d (t+1)

def first (w : Run C I X) (d : C → I) (t : ℕ) :=
  t < w.last d ∧ (∀ s ≤ t, w.live d s) ∧ ¬ w.live d (t+1)

theorem critical (w : Run C I X) (d : C → I) (bad : ¬ w.wins d) :
    ∃ t, first w d t ∧ sole (w.showNode (w.trace d t)) (d (w.showNode (w.trace d t)).color) := by
  have deathAt : ∃ k, ¬ w.live d k := ⟨_,fun h => bad (w.end_ok d h)⟩
  let k := Nat.find deathAt
  have gone : ¬ w.live d k := Nat.find_spec deathAt
  have zero : k≠0 := by intro e;rw [e] at gone;exact gone (w.root d)
  have le : k ≤ w.last d := Nat.find_min' deathAt (fun h => bad (w.end_ok d h))
  have prev (s : ℕ) (lt : s < k) : w.live d s := not_not.mp (Nat.find_min deathAt lt)
  obtain ⟨t,e⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have lt : t < w.last d := by omega
  have now : w.live d t := prev _ (by omega)
  rw [e] at gone
  exact ⟨t,⟨lt,fun s hs => prev _ (by omega),gone⟩,(death _ _).mp
    ⟨w.before d t lt now,fun h => gone (w.preserves d t lt h)⟩⟩

def marks (w : Run C I X) (c : C) (i : I) (d : C → I) (t : ℕ) :=
  first w d t ∧ (w.showNode (w.trace d t)).color=c ∧ d c=i ∧
    sole (w.showNode (w.trace d t)) i

theorem spectrum (w : Run C I X) (fails : ∀ d, ¬ w.wins d) :
    ∃ c, ∀ i, ∃ d t, marks w c i d t := by
  choose t hit loss using fun d => critical w d (fails d)
  obtain ⟨c,all⟩ := all_choices (I:=I) (fun d => (w.showNode (w.trace d (t d))).color)
  refine ⟨c,fun i => ?_⟩
  obtain ⟨d,col,e⟩ := all i
  have a := loss d
  rw [col,e] at a
  exact ⟨d,t d,hit _,col,e,a⟩

/-- Side repairs are arbitrary actual candidate programs; only the
success bit and, on success, one nonconstant tag of the returned index
need be visible in the color. -/
theorem no_repair {J : Type} (w : Run C I X) (c : C)
    (surj : ∀ i, ∃ d t, marks w c i d t)
    (tag : I → Bool) (both : ∀ b, ∃ i, tag i=b)
    (program : J → X → Option I) (read : J → C → Option Bool)
    (valid : ∀ j x i, program j x = some i → (w.showNode x).alive i)
    (visible : ∀ j x, Option.map tag (program j x) = read j (w.showNode x).color) :
    ∀ j, read j c=none := by
  intro j
  cases e : read j c with
  | none => rfl
  | some b =>
    obtain ⟨i,h⟩ := both (!b)
    obtain ⟨d,t,_,col,_,only⟩ := surj i
    have r := visible j (w.trace d t)
    rw [col,e] at r
    cases u : program j (w.trace d t) with
    | none => simp [u] at r
    | some k =>
      have a := (only.2 k).mp (valid j _ _ u)
      simp [u,a,h] at r
end
end LossPalette
