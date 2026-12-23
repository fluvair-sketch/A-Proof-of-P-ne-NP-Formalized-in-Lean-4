import PositiveTest

/-! # Exact local translation: a coarser report on the translated inputs

Only a chosen domain is constrained. The implication on observations is in
the opposite direction from an ordinary refinement of the same queries.
-/
namespace DescentLaw
open LivePairs LiveFork PNP
open scoped Classical
noncomputable section
variable {X Y Z U : Type}

/-- Equality of old reports must suffice for equality of the new reports. -/
def Descends (S : Set X) (old : X → Y) (post : X → Z) :=
  ∀ x ∈ S, ∀ y ∈ S, old x = old y → post x = post y

theorem factor_iff [Nonempty Z] (S : Set X) (old : X → Y) (post : X → Z) :
    Descends S old post ↔ ∃ D : Y → Z, ∀ x ∈ S, post x = D (old x) := by
  constructor
  · intro h
    let D (a : Y) := if hit : ∃ x ∈ S, old x = a then post hit.choose else Classical.ofNonempty
    refine ⟨D,fun x hx => ?_⟩
    have hit : ∃ y ∈ S, old y = old x := ⟨x,hx,rfl⟩
    unfold D
    rw [dite_eq_left hit]
    exact h x hx hit.choose hit.choose_spec.1 hit.choose_spec.2.symm
  · rintro ⟨D,h⟩ x hx y hy e
    rw [h x hx,h y hy,e]

/-- All nonlinear Boolean postprocessing, not just the coordinate sums. -/
theorem every_bit (S : Set X) (old : X → Y) (post : X → Z) : Descends S old post ↔
    ∀ d : Z → Bool, ∃ c : Y → Bool, ∀ x ∈ S, d (post x) = c (old x) := by
  constructor
  · intro h d
    exact (factor_iff S old (fun x => d (post x))).mp (fun x hx y hy e => congrArg d (h x hx y hy e))
  · intro h x hx y hy e
    obtain ⟨c,hc⟩ := h (fun z => decide (z = post y))
    have eq := (hc x hx).trans ((congrArg c e).trans (hc y hy).symm)
    exact of_decide_eq_true (eq.trans (decide_eq_true rfl))

def Payload (S : Set Query) (E : Query → Query) :=
  ∀ q ∈ S, ∀ b, Forced q b → Forced (E q) b

/-- The observation law plus the original mathematical obligation on bits. -/
structure Law (S : Set Query) (old : Query → Y) (fresh : Query → Z) (E : Query → Query) : Prop where
  fibers : Descends S old (fresh ∘ E)
  keeps : Payload S E

variable {S T : Set Query} {W : Query → Y} {V : Query → Z} {R : Query → U}
  {E G : Query → Query}

theorem Law.read [Nonempty Z] (h : Law S W V E) :
    ∃ D : Y → Z, ∀ q ∈ S, V (E q) = D (W q) := (factor_iff _ _ _).mp h.fibers

theorem Law.comp (h : Law S W V E) (g : Law T V R G) (into : Set.MapsTo E S T) :
    Law S W R (G ∘ E) := by
  refine ⟨?_,?_⟩
  · exact fun x hx y hy e => g.fibers (E x) (into hx) (E y) (into hy) (h.fibers x hx y hy e)
  · exact fun x hx b a => g.keeps _ (into hx) b (h.keeps x hx b a)

theorem Law.restrict (h : Law S W V E) (sub : T ⊆ S) : Law T W V E :=
  ⟨fun x hx y hy eq => h.fibers x (sub hx) y (sub hy) eq,
   fun x hx => h.keeps x (sub hx)⟩

def Solves (S : Set Query) (W : Query → Y) :=
  ∃ d : Y → Bool, ∀ x ∈ S, ∀ b, Forced x b → d (W x) = b

def Clash (S : Set Query) (W : Query → Y) :=
  ∃ x ∈ S, ∃ y ∈ S, Forced x false ∧ Forced y true ∧ W x = W y

theorem clash_iff (S : Set Query) (W : Query → Y) : Clash S W ↔ ¬ Solves S W := by
  constructor
  · rintro ⟨x,hx,y,hy,a,b,e⟩ ⟨d,ok⟩
    exact Bool.false_ne_true (((ok x hx false a).symm.trans (congrArg d e)).trans (ok y hy true b))
  · intro failure
    by_contra clean
    apply failure
    refine ⟨fun v => decide (∃ y ∈ S, Forced y true ∧ W y = v),?_⟩
    intro x hx b f
    cases b
    · apply decide_eq_false
      rintro ⟨y,hy,fy,e⟩
      exact clean ⟨x,hx,y,hy,f,fy,e.symm⟩
    · exact decide_eq_true ⟨x,hx,f,rfl⟩

theorem Law.pullback (h : Law S W V E) (into : Set.MapsTo E S T) (win : Solves T V) :
    Solves S W := by
  obtain ⟨d,ok⟩ := win
  obtain ⟨c,hc⟩ := (every_bit _ _ _).mp h.fibers d
  exact ⟨c,fun x hx b f => (hc x hx).symm.trans (ok _ (into hx) b (h.keeps x hx b f))⟩

theorem Law.carry (h : Law S W V E) (into : Set.MapsTo E S T) (mixed : Clash S W) :
    Clash T V := by
  obtain ⟨x,hx,y,hy,a,b,e⟩ := mixed
  exact ⟨_,into hx,_,into hy,h.keeps _ hx _ a,h.keeps _ hy _ b,h.fibers x hx y hy e⟩

/-- For finite observations, adding a side label allows arbitrary different
child policies but the old level may recombine them whenever the label was
already read there. This is not a claim about the number of time steps. -/
theorem cell_iff {I : Type} (S : Set Query) (W : Query → Y) (label : Query → I)
    (visible : Descends S W label) :
    Solves S W ↔ ∀ i, Solves {x | x ∈ S ∧ label x = i} W := by
  constructor
  · rintro ⟨d,ok⟩ i
    exact ⟨d,fun x h => ok x h.1⟩
  · intro all
    by_contra fail
    obtain ⟨x,hx,y,hy,a,b,e⟩ := (clash_iff _ _).mpr fail
    apply (clash_iff _ _).mp _ (all (label x))
    exact ⟨x,⟨hx,rfl⟩,y,⟨hy,(visible x hx y hy e).symm⟩,a,b,e⟩

/-- One new splitter is harmless after rewriting exactly when it becomes
constant on each transported old fiber, jointly with the prior report. -/
theorem extend (S : Set Query) (W : Query → Y) (V : Query → Z) (extra : Query → U)
    (E : Query → Query) :
    Law S W (fun x => (V x,extra x)) E ↔ Law S W V E ∧ Descends S W (extra ∘ E) := by
  constructor
  · intro h
    exact ⟨⟨fun x hx y hy e => congrArg Prod.fst (h.fibers x hx y hy e),h.keeps⟩,
      fun x hx y hy e => congrArg Prod.snd (h.fibers x hx y hy e)⟩
  · rintro ⟨h,add⟩
    exact ⟨fun x hx y hy e => Prod.ext (h.fibers x hx y hy e) (add x hx y hy e),h.keeps⟩
end
end DescentLaw
