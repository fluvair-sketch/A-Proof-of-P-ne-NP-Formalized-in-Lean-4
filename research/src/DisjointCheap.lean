import DisjointBits
import SensitivityResult

/-! For the number of large edges only, use the zero component
as a constant fallback on the beta-zero layer. This is a different
objective from minimizing the largest individual image distance. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

def basic (n : ℕ) (a : TotalAssignment) : TotalAssignment :=
  if a (B n) then set (page n) false a else Sensitivity.fill n false a
def simple (n : ℕ) (x : Bits) := encode (page n) (basic n (Assignment.get x))

theorem legal_basic (e : 0<n) (g : valid n true a) : valid n false (basic n a) := by
  unfold basic;split
  · exact returnable g (by assumption)
  exact lower e g _
theorem works (e : 0<n) : restorer n (simple n) := by
  refine ⟨fun a p => emits (legal_basic e (exact (emits p))),?_⟩
  intro a p
  have b : B n<size (page n) := by
    have k := top_width (page n)
    unfold B N size;omega
  have z : B n≠N n := by unfold B;omega
  have k : Assignment.get (encode (page n) (set (page n) true a)) (B n)=true :=
    (Assignment.ofFn_get _ b).trans ((away z).trans (beta p))
  unfold simple
  rw [basic,ite_eq_left k]
  have t := fixes_all e a p
  rw [action,project,ite_eq_left k] at t
  exact t

theorem same_bit (h : Chambers.near u v) (t : u (B n)=v (B n)) :
    hamming n (basic n u) (basic n v)≤1 := by
  obtain ⟨i,k⟩ := h
  apply near
  refine ⟨i,fun j l => ?_⟩
  rw [basic,basic,t];split
  · by_cases m : j=N n
    · subst j;rw [N,at_mode,at_mode]
    exact (away m).trans ((k _ l).trans (away m).symm)
  exact fixed_index _ (fun _ _ => k j l)
theorem mixed (e : 0<n) (t : Chambers.near u v) (a : u (B n)=true)
    (b : v (B n)=false) (g : valid n true u) (no : value n u=false) :
    hamming n (basic n u) (basic n v)≤6*n := by
  obtain ⟨j,l⟩ := t
  have y : B n=j := by
    by_contra d
    exact Bool.false_ne_true (b.symm.trans ((l _ d).symm.trans a))
  subst j
  have h := returnable g a
  let w := set (page n) false u
  have x : value n w=false := (away (by rw [xloc];omega : X n 0≠N n)).trans no
  rw [basic,basic,ite_eq_left a,ite_eq_right (show ¬v (B n)=true by simp [b])]
  refine (cost (S:=lastSet n) (fun i q => ?_)).trans (last_card _).le
  refine (direct e h i q).symm.trans ?_
  change Sensitivity.fill n (value n w) w i=_
  rw [x]
  exact fixed_index _ (fun r y => (away r).trans (l i y))

theorem required (e : 0<n) (t : Chambers.near u v) (g : valid n true u)
    (h : valid n true v) (m : 8*n+1≤hamming n (basic n u) (basic n v)) :
    (u (B n)=true ∧ v (B n)=false ∧ value n u=true) ∨
    (v (B n)=true ∧ u (B n)=false ∧ value n v=true) := by
  have c : u (B n)≠v (B n) := fun q => by have := same_bit t q;omega
  cases x : u (B n) <;> cases y : v (B n)
  · exact (c (x.trans y.symm)).elim
  · refine .inr ⟨rfl,rfl,?_⟩
    by_contra! k
    have d : Chambers.near v u := by
      obtain ⟨i,l⟩ := t
      exact ⟨i,fun _ p => (l _ p).symm⟩
    have z := mixed e d y x h (Bool.eq_false_iff.mpr k)
    have l : changes n (basic n v) (basic n u)=changes n (basic n u) (basic n v) := by
      ext i; simp only [changes,Finset.mem_filter]; exact and_congr_right fun _ => ne_comm
    rw [hamming,l] at z;unfold hamming at m;omega
  · refine .inl ⟨rfl,rfl,?_⟩
    by_contra! p;have := mixed e t x y g (Bool.eq_false_iff.mpr p);omega
  exact (c (x.trans y.symm)).elim

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
