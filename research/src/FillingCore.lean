import OffsetPublic

/-! Projection of a cubical complex versus filling the faces of
the projected Boolean solutions. The domain is always the same
actual CNF; the distinction is an exchange of two quantifiers. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

def put (j : ℕ) (d : Bool) (a : TotalAssignment) := Function.update a j d
def available (φ : CNF) (j : ℕ) (a : TotalAssignment) (d : Bool) := vertex φ (put j d a)
def each (φ : CNF) (j : ℕ) (p : Space) := ∀ a, corner p a → ∃ d, available φ j a d
def uniform (φ : CNF) (j : ℕ) (p : Space) := ∃ d, ∀ a, corner p a → available φ j a d
def refill (φ : CNF) (j : ℕ) := {p | unit p ∧ p j=1/2 ∧ each φ j p}
def projected (φ : CNF) (j : ℕ) := erase j '' cube φ
def absent (φ : CNF) (j : ℕ) (p : Space) := p∈refill φ j ∧ p∉projected φ j
def differs (φ : CNF) (j : ℕ) := ∃ p, absent φ j p

@[simp] theorem bit (a : TotalAssignment) (d : Bool) (j : ℕ) : put j d a j=d :=
  Function.update_self _ _ _
theorem off (a : TotalAssignment) (d : Bool) (h : i≠j) : put j d a i=a i :=
  Function.update_of_ne h _ _
theorem same (e : a j=d) : put j d a=a := by rw [put,←e,Function.update_eq_self]
theorem circle (j : ℕ) (d b : Bool) (a : TotalAssignment) :
    put j d (put j b a)=put j d a := by simp [put]
theorem point (a : TotalAssignment) (j : ℕ) (h : corner p a) (d : Bool) :
    corner (erase j p) (put j d a) := by
  intro i
  by_cases t : i=j
  · subst i;rw [erase,here];norm_num
  rw [erase,there t,off _ _ t];exact h i

theorem compatibility (t : corner (erase j p) a) :
    corner p (put j (pick p j) a) := by
  intro i
  by_cases n : i=j
  · subst i;rw [bit];exact Chambers.Geo.round _ _
  have k := t i
  rw [erase,there n] at k
  rw [off _ _ n];exact k

theorem real (φ : CNF) (j : ℕ) (p : Space) :
    p∈projected φ j ↔ unit p ∧ p j=1/2 ∧ uniform φ j p := by
  constructor
  · rintro ⟨q,h,rfl⟩
    exact ⟨Offset.put_unit _ h.1 (by norm_num [Flags.unit]),here _ _ _,pick q j,
      fun a c => h.2 _ (compatibility c)⟩
  rintro ⟨u,r,d,v⟩
  let b : ℝ := if d then 1 else 0
  refine ⟨set j p b,⟨Offset.put_unit _ u (by unfold b;split <;> simp [Flags.unit]),
    fun a c => ?_⟩,?_⟩
  · have t : corner p a := by
      intro i;by_cases e : i=j
      · subst i;rw [r];norm_num
      have x := c i;rw [there e] at x;exact x
    have g := c j
    rw [here] at g
    have k : a j=d := by
      cases d
      · exact g.1 rfl
      exact g.2 rfl
    have h := v _ t
    rwa [available,same k] at h
  rw [erase,Offset.again,Offset.set,←r,Function.update_eq_self]

theorem included (φ : CNF) (j : ℕ) : projected φ j⊆refill φ j := by
  intro p h
  obtain ⟨u,k,d,t⟩ := (real _ _ _).mp h
  exact ⟨u,k,fun _ c => ⟨d,t _ c⟩⟩
theorem outside : absent φ j p ↔ unit p ∧ p j=1/2 ∧ each φ j p ∧ ¬uniform φ j p := by
  simp only [absent,refill,Set.mem_ofPred_eq,real];tauto
theorem equality : ¬differs φ j ↔ projected φ j=refill φ j := by
  constructor
  · intro t
    exact Set.Subset.antisymm (included _ _) (fun p h =>
      Classical.byContradiction (fun f => t ⟨p,h,f⟩))
  rintro e ⟨p,a,k⟩
  exact k (e.symm ▸ a)

theorem opposite (e : absent φ j p) (d : Bool) :
    ∃ a, corner p a ∧ available φ j a d ∧ ¬available φ j a (!d) := by
  obtain ⟨_,_,h,n⟩ := outside.mp e
  have v : ¬∀ a, corner p a → available φ j a (!d) := fun t => n ⟨_,t⟩
  push Not at v
  obtain ⟨a,k,q⟩ := v
  obtain ⟨b,m⟩ := h a k
  have f : b=d := by
    by_contra n
    have y : b= !d := by revert n;cases b <;> cases d <;> decide
    exact q (y ▸ m)
  exact ⟨a,k,f ▸ m,q⟩

theorem support (t : p∈refill φ j) (h : corner p a) (d : Bool) (e : j<width φ) :
    ∀ i, width φ≤ i → put j d a i=false := by
  obtain ⟨b,v⟩ := t.2.2 _ h
  intro i l
  have m : i≠j := by omega
  rw [off _ _ m,←off a b m]
  exact v.1 i l

theorem in_range (h : differs φ j) : j<width φ := by
  obtain ⟨p,t⟩ := h
  obtain ⟨a,_,v,_⟩ := opposite t true
  by_contra! k
  exact Bool.false_ne_true ((v.1 j k).symm.trans (bit _ _ _))
end
end KnotRoundTrip.Next.Filling
