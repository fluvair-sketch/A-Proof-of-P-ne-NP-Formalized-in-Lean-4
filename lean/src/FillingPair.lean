import FillingCore

/-! A missing face has vertices forcing opposite values. They may
be diagonally opposite corners of a square. All the intermediate
corners of their span still have a Boolean completion. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

def between (j : ℕ) (a b c : TotalAssignment) :=
  ∀ i, i≠j → c i=a i ∨ c i=b i
def oppositeAt (φ : CNF) (j : ℕ) (a b : TotalAssignment) :=
  (available φ j a false ∧ ¬available φ j a true) ∧
  (available φ j b true ∧ ¬available φ j b false) ∧
  ∀ c, between j a b c → ∃ d, available φ j c d
def span (j : ℕ) (a b : TotalAssignment) : Space :=
  fun i => if i=j then 1/2 else if a i=b i then draw a i else 1/2

theorem span_unit (j : ℕ) (a b : TotalAssignment) : unit (span j a b) := by
  intro i;unfold span draw;split_ifs <;> norm_num
theorem corners (j : ℕ) (a b c : TotalAssignment) : corner (span j a b) c ↔ between j a b c := by
  constructor
  · intro h i k
    by_cases l : a i=b i
    · exact .inl (Chambers.Geo.agree h i (by rw [span,ite_eq_right k,ite_eq_left l]))
    revert l;generalize a i=f;generalize b i=g;generalize c i=r;decide +revert
  intro h i
  rw [span];split
  · norm_num
  rename_i k
  split
  · rename_i l
    have e := h i k
    rw [←l] at e
    rw [or_self] at e
    rw [e,draw]
    cases a i <;> norm_num
  norm_num

theorem missing (v : oppositeAt φ j a b) : absent φ j (span j a b) := by
  rw [outside]
  refine ⟨span_unit _ _ _,ite_eq_left rfl,fun c h => v.2.2 c ((corners _ _ _ _).mp h),?_⟩
  rintro ⟨d,h⟩
  cases d
  · exact v.2.1.2 (h b ((corners _ _ _ _).mpr fun _ _ => .inr rfl))
  exact v.1.2 (h a ((corners _ _ _ _).mpr fun _ _ => .inl rfl))
theorem actual (h : p∈refill φ j) (f : corner p a) (g : corner p b) (r : between j a b c) :
    corner p c := by
  intro i
  by_cases k : i=j
  · subst i;rw [h.2.1];norm_num
  rcases r i k with e|e
  · rw [e];exact f _
  rw [e];exact g _

theorem difference (t : oppositeAt φ j a b) : ∃ i, i≠j ∧ a i≠b i := by
  by_contra! h
  have q : put j false b=put j false a := by
    funext i
    by_cases n : i=j
    · subst i;rw [bit,bit]
    rw [off _ _ n,off _ _ n,h i n]
  exact t.2.1.2 (by rw [available,q];exact t.1.1)

theorem range (t : oppositeAt φ j a b) (k : i≠j) (p : a i≠b i) : i<width φ := by
  by_contra! u
  have l := t.1.1.1 i u
  have r := t.2.1.1.1 i u
  rw [off _ _ k] at l r
  exact p (l.trans r.symm)

theorem inside (t : absent φ j p) :
    ∃ a b, corner p a ∧ corner p b ∧ oppositeAt φ j a b := by
  obtain ⟨a,u,h,g⟩ := opposite t false
  obtain ⟨b,v,f,r⟩ := opposite t true
  exact ⟨a,b,u,v,⟨h,g⟩,⟨f,r⟩,fun _ y => t.1.2.2 _ (actual t.1 u v y)⟩

def clean (j : ℕ) (a : TotalAssignment) := put j false a
theorem orient (t : oppositeAt φ j a b) : oppositeAt φ j (clean j a) (clean j b) := by
  have eq (x : TotalAssignment) (i : Bool) : available φ j (clean j x) i ↔ available φ j x i := by
    rw [clean,available,circle];rfl
  rw [oppositeAt,eq,eq,eq,eq]
  refine ⟨t.1,t.2.1,fun c h => t.2.2 c fun i k => ?_⟩
  have e := h i k
  rwa [clean,clean,off _ _ k,off _ _ k] at e
end
end KnotRoundTrip.Next.Filling
