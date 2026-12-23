import HGuide

/-! Exact normalization of the hidden tests. Only strands with
common zero input are used as distinguished leaves. -/
namespace KnotRoundTrip.Next.Universal.Hide
open Frame (joins)
open Switch (reference after desired choice)
open KnotRoundTrip.Next.Universal.Small (Tuple data Checks Quiet)
open scoped Classical
noncomputable section
variable {I : Type} (n : ℕ) (f : ℕ → I) (l h : I → Bool) (s : Bool)

def read (v : Tuple I) (i : I) :=
  test (data v (.inr i)) (Switch.label l h v i) (value (data v) (mask n f)) (reference v 2)

def hit (u : Tuple I) := before n f u ∧ ∀ i, ¬reserved n f i → read n f l h (after s u) i=1
def zeros := ∀ k<2^n, l (f k)=false ∧ h (f k)=false
theorem size_zero (eq : zeros n f l h) {i : I} (z : reserved n f i) :
    desired s l h i=0 := by
  obtain ⟨k,b,rfl⟩ := z
  rw [desired,(eq _ b).1,(eq _ b).2]
  cases s <;> rfl

variable {u : Tuple I} {p : S}

theorem moved (q : before n f u) (g : ∀ j, reference u j=conj p (ref j)) (i : I) :
    read n f l h (after s u) i=1 ↔ data u (.inr i)=conj p (ref (desired s l h i)) := by
  have r : Ready (after s u) p s := by
    rw [Ready,Switch.atRef];exact Switch.transfer p g s
  have a (k : ℕ) (v : k<2^n) : data (after s u) (.inr (f k))=conj p (ref 0) := by
    rw [Switch.out];exact pin q g ⟨k,v,rfl⟩
  have key : Switch.label l h (after s u) i=conj p (ref (desired s l h i)) := by
    rw [Switch.label,Switch.atRef,Switch.intended p g s,g];rfl
  have e : reference (after s u) 2=conj p (ref 2) := (r 2).trans
    (congrArg (conj p) (constants s).2.2.2)
  rw [read,Switch.out,key,enabled r a,e]
  let b := if s then h i else l i
  have val : ref (desired s l h i)=bit b := by
    change ref (choice b)=bit b
    cases b <;> rfl
  rw [val]
  exact rotated _ b p

theorem ordinary (q : Quiet u) : hit n f l h s u := by
  have low : Frame.quiet (reference u) := fun a b => q (.inl a) (.inl b)
  have t := Small.quiet_pass (desired s l h) u q
  constructor
  · refine ⟨fun j => t (.inl j),fun i => ⟨?_,?_⟩⟩
    · intro _ j;exact Frame.prod (q _ _) (q _ _)
    intro _ j
    rw [inactive low];exact q _ _
  intro i _
  let v := after s u
  have same (j k) : joins (data v j) (data v k) := Strand.steady q _ j k
  have all (j : Name I) : joins (data v (.inr i)*Switch.label l h v i) (data v j) :=
    Frame.prod (same _ _) (Frame.symm (Switch.fixed
      (g:=reference v) (fun a => same j (.inl a)) (Switch.select _ _)))
  have off := (Small.trivial _ _).mpr (Switch.fixed all (mask n f))
  change Small.commutator (Small.commutator _ _ ) _=1
  rw [off]
  simp [Small.commutator]

theorem both (a b : Bool) : joins (ref (choice a)) (ref (choice b)) := by
  cases a <;> cases b
  · exact Frame.self _
  · exact Frame.reference.f02
  · exact Frame.symm Frame.reference.f02
  exact Frame.self _

theorem valid (pre : Switch.pass (reference u)) (g : ∀ j, reference u j=conj p (ref j))
    (e : ∀ i, data u (.inr i)=conj p (ref (desired s l h i)))
    (z : zeros n f l h) : hit n f l h s u := by
  have q : before n f u := by
    refine ⟨pre,fun i => ⟨?_,?_⟩⟩
    · intro a j
      have d := Frame.transported (Frame.reference.tag 0) p
      rw [e,size_zero n f l h s z a,g,Frame.square d];simp [joins]
    intro _ j;rw [e]
    cases j with
    | inl j =>
      rw [standard g,Frame.transfer]
      exact both _ false
    | inr j =>
      rw [guide,e,Frame.transfer]
      exact both _ _
  exact ⟨q,fun i _ => (moved _ _ _ _ _ q g i).mpr (e i)⟩

theorem equivalent (z : zeros n f l h) (u : Tuple I) :
    hit n f l h s u ↔ Checks (desired s l h) u := by
  constructor
  · rintro ⟨a,b⟩
    rcases Switch.alternatives a.1 with c|⟨t,g⟩
    · exact Small.quiet_pass _ u (quiet a c)
    have d : data u=Frame.orbit (desired s l h) t := by
      funext j
      cases j with
      | inl j => exact g _
      | inr i =>
        change data u (.inr i)=conj t (ref (desired s l h i))
        by_cases v : reserved n f i
        · rw [size_zero _ _ _ _ _ z v];exact pin a g v
        exact (moved n f l h s a g i).mp (b i v)
    rw [Small.recovery _ t u d]
    exact Small.shifted_pass _ _
  intro pass
  rcases Small.mixed pass with q|⟨p,e⟩
  · exact ordinary _ _ _ _ _ q
  have g := (congrArg data e).trans (Small.values _ p)
  exact valid n f l h s (fun j => pass (.inl j))
    (p:=p) (fun j => congrFun g (.inl j)) (fun i => congrFun g (.inr i)) z

end
end KnotRoundTrip.Next.Universal.Hide
