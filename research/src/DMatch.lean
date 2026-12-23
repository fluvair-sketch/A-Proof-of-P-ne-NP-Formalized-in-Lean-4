import DCube

/-! An accepting assignment for any different pair of data sets.
All selector variables are supported below the final sentinel. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Whether address j is a chosen slot or an earlier live state. -/
def activeAt (b i j : ℕ) := j=slot b i ∨ (b < j ∧ j ≤ b+2*i ∧ (j-b)%2=0)
def high (k i j l x : ℕ) := x=0 ∨ x=last k ∨ activeAt 0 i x ∨ activeAt (2*k) j x ∨
  activeAt (4*k) l x
def plan (k i j l : ℕ) : TotalAssignment := fun x => decide (high k i j l x)

structure Selects (a : TotalAssignment) (b n i : ℕ) : Prop where
  prior : ∀ j, j ≤ n → (a (flag b j)=true ↔ j ≤ i)
  exact : ∀ j, j < n → (a (slot b j)=true ↔ j=i)

structure Vector (a : TotalAssignment) (i j : Fin k) (l : Fin (2*k)) : Prop where
  start : a 0=true
  stop : a (last k)=true
  row : Selects a 0 k i.val
  col : Selects a (2*k) k j.val
  tag : Selects a (4*k) (2*k) l.val

theorem chart (i j : Fin k) (l : Fin (2*k)) :
    Vector (plan k i.val j.val l.val) i j l := by
  have f := i.isLt
  have g := j.isLt
  have h := l.isLt
  refine ⟨decide_eq_true (.inl rfl),decide_eq_true (.inr (.inl rfl)),⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intro u r
    rw [plan,decide_eq_true_iff]
    simp only [high,activeAt,flag,slot,last]
    first | omega | (split <;> omega)

theorem pin {a : TotalAssignment} {i j : Fin k} {l : Fin (2*k)}
    (h : Vector a i j l) (u : Data k) :
    ban u a ↔ ∀ r : Fin k, bit r (u (i,j,r))≠l := by
  constructor
  · intro p r eq
    have t := p (i,j,r) ((h.row.exact _ i.isLt).mpr rfl) ((h.col.exact _ j.isLt).mpr rfl)
    have ok := (h.tag.exact _ (bit r (u (i,j,r))).isLt).mpr (congrArg Fin.val eq)
    exact Bool.false_ne_true (t.symm.trans ok)
  rintro p ⟨s,t,r⟩ y z
  have first : s=i := Fin.ext ((h.row.exact _ s.isLt).mp y)
  have second : t=j := Fin.ext ((h.col.exact _ t.isLt).mp z)
  subst s;subst t
  exact Bool.eq_false_iff.mpr (fun pos => p r (Fin.ext
    ((h.tag.exact _ (bit r (u (i,j,r))).isLt).mp pos)))

theorem obey {u v : Data k} {i j r : Fin k} {a : TotalAssignment}
    (ok : Vector a i j (bit r (u (i,j,r)))) (ne : u (i,j,r)≠v (i,j,r)) :
    CNF.evalTotal a (formula u v)=true := by
  refine (works _ _ _).mpr ⟨(pin ok _).mpr ?_,
    ⟨sufficient i.isLt ok.row.prior ok.row.exact,
    sufficient j.isLt ok.col.prior ok.col.exact,
    sufficient (bit r (u (i,j,r))).isLt ok.tag.prior ok.tag.exact,fun _ => ok.stop⟩,
    (pin ok _).mpr ?_⟩
  · intro t e
    obtain ⟨rfl,z⟩ := unique_bit.mp e
    exact (by decide : ∀ b : Bool, (!b)≠b) _ z
  intro t e
  obtain ⟨rfl,z⟩ := unique_bit.mp e
  exact ne z.symm

theorem line {a : TotalAssignment} {b n : ℕ} (h : valid a b n) (t : a 0=true) :
    ∃ i : Fin n, Selects a b n i.val := by
  obtain ⟨i,m⟩ := chosen h t
  exact ⟨i,⟨fun j l => active h i.isLt m l,fun j l => single h i.isLt m l⟩⟩

theorem structure_high {u v : Data k} {a : TotalAssignment}
    (h : CNF.evalTotal a (formula u v)=true) (t : a 0=true) :
    ∃ (i j : Fin k) (l : Fin (2*k)), Vector a i j l := by
  obtain ⟨_,⟨f,g,s,e⟩,_⟩ := (works _ _ _).mp h
  obtain ⟨i,r⟩ := line f t
  obtain ⟨j,c⟩ := line g t
  obtain ⟨l,w⟩ := line s t
  exact ⟨i,j,l,t,e t,r,c,w⟩

theorem possible (u v : Data k) :
    (∃ a : TotalAssignment, a 0=true ∧ CNF.evalTotal a (formula u v)=true) ↔ u≠v := by
  constructor
  · exact fun ⟨_,h,l⟩ => unequal u v l h
  intro ne
  obtain ⟨⟨i,j,r⟩,e⟩ := Function.ne_iff.mp ne
  have ok := chart i j (bit r (u (i,j,r)))
  exact ⟨_,ok.start,obey ok e⟩

end
end KnotRoundTrip.Next.Inside
