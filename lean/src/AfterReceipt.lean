import MovingFrame

/-! # Post-selection flags on an arbitrary system of legal returns

The observer fixes a batch of public predicates and actual programs. A
program is not given the test location. Distinguish the verdict of the
original verifier from that of a stricter comparison made after receipt.
-/
namespace AfterReceipt
open scoped Classical
noncomputable section
variable {X W A : Type}

def constantOn (R : X → W → Prop) (h : X → W → A) :=
  ∀ x u v, R x u → R x v → h x u = h x v

def answers (R : X → W → Prop) (f : X → W) :=
  ∀ x, (∃ w, R x w) → R x (f x)

theorem survival (R : X → W → Prop) (h : X → W → A) (f : X → W)
    (ok : answers R f) : constantOn R h ↔ ∀ x w, R x w → h x w = h x (f x) := by
  constructor
  · exact fun inv x w hw => inv x w _ hw (ok _ ⟨w,hw⟩)
  · exact fun pull x u v hu hv => (pull x u hu).trans (pull x v hv).symm

def distinguish (R : X → W → Prop) (f : X → W) (x : X) :=
  ∃ w, R x w ∧ ¬ R x (f x)

/-- Even a full record test separates a wrong choice of representative
without giving a witness of failure unless the old acceptance is lost. -/
theorem false_alarm {R : X → W → Prop} {f : X → W} {x : X}
    (acc : R x (f x)) : ¬ distinguish R f x := fun ⟨_,_,h⟩ => h acc

/-- A fixed public-input preserving edit cannot switch an intrinsic
verdict, no matter how the edit is selected after receipt. -/
theorem no_internal_jump {R : X → W → Prop} {h : X → W → A}
    (inv : constantOn R h) {I : Type} (act : X → I → W → W)
    (legal : ∀ x a w, R x w → R x (act x a w))
    (x : X) (w : W) (ok : R x w) (u : List I) :
    R x (u.foldl (fun v a => act x a v) w) ∧
    h x (u.foldl (fun v a => act x a v) w) = h x w := by
  induction u generalizing w with
  | nil => exact ⟨ok,rfl⟩
  | cons i u ih =>
    have t := ih _ (legal x i w ok)
    exact ⟨t.1,inv x _ _ t.1 ok⟩

/-- For a *single* ordinary forced parent, whichever witness came back,
the read-out of its next bit agrees with the forced sign. -/
theorem forced_bit {p : LivePairs.Query} {b i j : Bool} (f : LiveFork.Forced p b)
    (x : LivePairs.yes (LiveFork.child p i)) (y : LivePairs.yes (LiveFork.child p j)) :
    i=j := FixedEndpoint.answer_fixed f x y

/-- A family of selectors challenged jointly on the SAME input. -/
theorem enhanced {R : X → W → Prop} {f : A → X → W} (s : Finset A) (x : X)
    (live : ∃ w, R x w) : (∀ i ∈ s, distinguish R (f i) x) ↔
    ¬ ∃ i ∈ s, R x (f i x) := by
  constructor
  · rintro all ⟨i,hi,a⟩;exact false_alarm a (all i hi)
  · intro no i hi
    obtain ⟨w,ok⟩ := live
    exact ⟨w,ok,fun h => no ⟨i,hi,h⟩⟩
end
end AfterReceipt
