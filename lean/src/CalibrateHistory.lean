import CalibrateSources

/-! A finite system with a fresh hidden bit per completed cycle.
The readout at time t contains the answers for all i<t. It may
also contain arbitrary other data. The two bounds distinguish
every possible history from just one persistent history. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

open Finset
structure Device (S V : Type) where
  view : S → ℕ → V
  next : S → ℕ → Bool
  reveals : ∀ s r t, view s t=view r t → ∀ i<t, next s i=next r i

variable {S V : Type} (A : Device S V) {n : ℕ}
def uncertain (s : S) (t : ℕ) :=
  ∃ r, A.view r t=A.view s t ∧ A.next r t≠A.next s t
def fresh (A : Device S V) (n : ℕ) := ∀ s t, t<n → uncertain A s t

theorem recoverable (s : S) (t : ℕ) :
    ¬uncertain A s t ↔
      ∃ f : V → Bool, ∀ r, A.view r t=A.view s t → f (A.view r t)=A.next r t := by
  refine ⟨fun u => ⟨fun _ => A.next s t,fun r q => ?_⟩,?_⟩
  · exact Eq.symm (Classical.byContradiction fun p => u ⟨r,q,p⟩)
  rintro ⟨f,k⟩ ⟨r,h,p⟩
  exact p ((k r h).symm.trans ((congrArg f h).trans (k _ rfl)))

theorem spells [Nonempty S] (h : fresh A n) (f : ℕ → Bool) (m : ℕ) (l : m≤n) :
    ∃ s, ∀ i<m, A.next s i=f i := by
  induction m with
  | zero => exact ⟨Classical.arbitrary S,fun _ t => (Nat.not_lt_zero _ t).elim⟩
  | succ m ih =>
    obtain ⟨s,p⟩ := ih (by omega)
    by_cases v : A.next s m=f m
    · exact ⟨s,fun i t => by by_cases e : i=m;exact e.symm ▸ v;exact p i (by omega)⟩
    obtain ⟨r,q,t⟩ := h s m l
    have y : A.next r m=f m := by
      revert t v
      generalize A.next r m=a
      generalize A.next s m=b
      generalize f m=c
      decide +revert
    refine ⟨r,fun i u => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ u) with e|rfl
    · exact (A.reveals _ _ _ q i e).trans (p i e)
    exact y

def trail (A : Device S V) (n : ℕ) (s : S) : Fin n → Bool := fun i => A.next s i.val

theorem all_patterns [Nonempty S] (h : fresh A n) : Function.Surjective (trail A n) := by
  intro u
  let f : ℕ → Bool := fun i => if e : i<n then u ⟨i,e⟩ else false
  obtain ⟨s,p⟩ := spells A h f n le_rfl
  exact ⟨s,funext fun i => (p i.val i.isLt).trans (dite_eq_left i.isLt)⟩

theorem all_bound [Fintype S] [Nonempty S] (h : fresh A n) :
    2^n≤Fintype.card S := by
  have t := Fintype.card_le_of_surjective (trail A n) (all_patterns A h)
  simpa using t

theorem single_bound [Fintype S] (s : S) (h : ∀ t<n, uncertain A s t) :
    n+1≤Fintype.card S := by
  choose f e p using fun i : Fin n => h i.val i.isLt
  have different (i j : Fin n) (l : i<j) : f i≠f j := by
    intro r
    exact p i (r.symm ▸ A.reveals _ _ _ (e j) _ l)
  have u : Function.Injective f := by
    intro i j t
    rcases lt_trichotomy i j with a|a|a
    · exact (different _ _ a t).elim
    · exact a
    exact (different _ _ a t.symm).elim
  have r : s∉univ.image f := by
    intro v
    obtain ⟨i,_,t⟩ := mem_image.mp v
    exact p i (congrArg (fun w => A.next w i) t)
  have y := card_le_univ (insert s (univ.image f))
  rwa [card_insert_of_notMem r,card_image_of_injective _ u,card_univ,Fintype.card_fin] at y

def record (f : S → ℕ → Bool) : Device S (ℕ → Bool) where
  view s t i := if i<t then f s i else false
  next := f
  reveals := by
    intro s r t e i p
    simpa [p] using congrFun e i

def cutoff (n : ℕ) := record (fun s : Fin (n+1) => fun i => decide (s.val=i))
theorem sharp (n : ℕ) :
    (∀ i<n, uncertain (cutoff n) (Fin.last n) i) ∧
    ¬uncertain (cutoff n) (Fin.last n) n := by
  constructor
  · intro i h
    refine ⟨⟨i,by omega⟩,funext fun j => ?_,?_⟩
    · by_cases k : j < i
      · simp [cutoff,record,k,show i≠j by omega,show n≠j by omega]
      simp [cutoff,record,k]
    simp [cutoff,record,h.ne']
  rintro ⟨r,e,t⟩
  have v : r.val≠n := by intro m;exact t (by simp [cutoff,record,m])
  have l : r.val<n := by omega
  have a := (cutoff n).reveals _ _ _ e _ l
  simp [cutoff,record,v.symm] at a
end
end KnotRoundTrip.Next.Calibration
