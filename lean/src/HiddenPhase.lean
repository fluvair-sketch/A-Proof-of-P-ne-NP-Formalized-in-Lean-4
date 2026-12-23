import Boundary
import Counterplay

/-! # What a usable history would have to supply on actual SAT inputs

We attach finite legal registers to actual verifying extensions. The public
report of a query is still the original `view`; the registers are not given
to a polynomial-time solver. No search procedure is assumed.
-/
namespace HiddenPhase
open PNP LivePairs LiveFork OnePoint ForkCover GermSquare DoubleRail Counterplay
open scoped Classical
noncomputable section

def history (q : Query) (n : ℕ) (X : Board) :=
  bounded (2*n+2) X ∧ ∃ (b : Bool) (w : PrefixLanguage.Word), Follow.Ext (child q b) w ∧ legal b X

theorem decode {q : Query} {n : ℕ} {X : Board} (h : history q n X) :
    yes (child q (Boundary.total X (2*n+2))) := by
  obtain ⟨bound,b,w,cert,ok⟩ := h
  have e := Boundary.reads X b (n+1) (by rw [Nat.mul_succ];exact bound) ok
  rw [Nat.mul_succ] at e
  rw [e]
  exact ⟨w,cert⟩

theorem phase {q : Query} {n : ℕ} {X : Board} {b : Bool} (h : history q n X)
    (f : Forced q b) : Boundary.total X (2*n+2) = b :=
  (f.2 _).mp (decode h)

theorem realize {q : Query} {b : Bool} (y : yes (child q b)) (u : Route) (n : ℕ) :
    history q n (half u n b) := by
  obtain ⟨w,cert⟩ := y
  exact ⟨(valid _ _ _).1,b,w,cert,(valid _ _ _).2⟩

/-- A single board common to every active input in S, not one board for
one line at a time. The verifying word is allowed to depend on q. -/
def joint (S : Set Query) (n : ℕ) := ∃ X, ∀ q ∈ S, active q → history q n X

theorem exact (S : Set Query) (n : ℕ) : joint S n ↔ universal S := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨_,fun q hq a => decode (h q hq a)⟩
  · rintro ⟨b,h⟩
    exact ⟨half (fun _ => false) n b,fun q hq a => realize (h q hq a) _ n⟩

/-- A common reply to the entire adaptive transcript, with one and the
same actual child witness through every finite stage for each query. -/
theorem answerable (A : Observer) (q : Query) (a : active q) :
    ∃ (b : Bool) (w : PrefixLanguage.Word), Follow.Ext (child q b) w ∧
      ∀ n, history q n (half (lane (ask A)) n b) ∧
        ∀ i ≤ n, DoubleRail.read (half (lane (ask A)) n b) (ask A i) = answer (ask A) i := by
  obtain ⟨b,w,cert⟩ := some_child a
  exact ⟨b,w,cert,fun n => ⟨realize (q:=q) (b:=b) ⟨w,cert⟩ _ n,(all_histories A n b).2.2⟩⟩

/-- Keeping all questions so far is unconditional. The lack of a full
common board is what still requires the mixed cell. -/
def dynamic (S : Set Query) (n : ℕ) :=
  (∀ A : Observer, ∀ q ∈ S, active q → ∃ X, history q n X ∧
    ∀ i ≤ n, DoubleRail.read X (ask A i) = answer (ask A) i) ∧ ¬ joint S n

theorem mixed_iff (S : Set Query) (n : ℕ) : dynamic S n ↔ mixed S := by
  rw [dynamic,exact,no_common_iff]
  refine ⟨And.right,fun m => ⟨?_,m⟩⟩
  intro A q _ a
  obtain ⟨b,_,_,ok⟩ := answerable A q a
  exact ⟨_,ok n⟩

/-- Stages may be prescribed as an arbitrary function of resolution.
Raising the hidden graph size cannot replace raising the public level. -/
theorem criterion (stage : ℕ → ℕ) : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, ∀ k, dynamic (cell z k) (stage k) := by
  rw [one_switch]
  apply exists_congr
  intro z
  rw [persistent]
  exact forall_congr' fun k => (mixed_iff _ _).symm
end
end HiddenPhase
