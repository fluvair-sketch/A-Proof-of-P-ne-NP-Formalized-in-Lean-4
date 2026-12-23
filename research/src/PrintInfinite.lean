import PrintBlock

/-! If the reservoir is not covered by any polynomial-time list
of candidates then all infinite thinnings of a suitable single
infinite subset, even with finite changes, suffer infinitely many
errors on one fixed relative language. The support itself has at
most one word of any length. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section
open BarrierRoundTrip.Relative (fast)
variable {R : Language}

def thin (H : Language) := ∀ x∈H, ∀ y∈H, x.length=y.length → x=y
def defeatsAll (A : Language) :=
  ∀ j : Job, ∀ m : ℕ, ∃ n>m, ¬(test j (oracle A) (rule n)=true ↔ containsLength A n)

theorem hard {A : Language} (p : defeatsAll A) : ¬fast (oracle A) (target A) := by
  intro h
  obtain ⟨j,t⟩ := OracleControl.from_det _ h
  obtain ⟨n,_,v⟩ := p j 0
  apply v
  have f := t (rule n)
  change test _ _ _=true ↔ containsLength A (rule n).length at f
  rwa [show (rule n).length=n from List.length_replicate] at f

theorem produce (p : ¬listed R) :
    ∃ H⊆R, H.Infinite ∧ thin H ∧ ∀ A, A.Infinite → Sparse.small A H →
      defeatsAll A ∧ ¬fast (oracle A) (target A) := by
  choose v r h using fun m => escapes p (can_list m) (far m)
  let d : ℕ → ℕ := Nat.rec 0 (fun _ u => delay (v u).length)
  let y := fun n => v (d n)
  have g (n) : d n < (y n).length := (le_max_left _ _).trans_lt (h (d n)).1
  have post (n) : (y n).length≤d (n+1) := le_max_left _ _
  have md : StrictMono d := strictMono_nat_of_lt_succ fun n => (g n).trans_le (post n)
  have my : StrictMono (fun n => (y n).length) :=
    strictMono_nat_of_lt_succ fun n => (post n).trans_lt (g (n+1))
  have large (n) : n≤d n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (md (Nat.lt_succ_self _)))
  have sub : Set.range y⊆R := by rintro _ ⟨n,rfl⟩;exact r _
  have pop : (Set.range y).Infinite :=
    (Sparse.infinite_iff _).mpr (fun n => ⟨_,⟨n,rfl⟩,(large n).trans_lt (g n)⟩)
  have narrow : thin (Set.range y) := by
    rintro _ ⟨n,rfl⟩ _ ⟨k,rfl⟩ e
    exact congrArg y (my.injective e)
  refine ⟨_,sub,pop,narrow,?_⟩
  rintro A inf ⟨b,w⟩
  suffices f : defeatsAll A from ⟨f,hard f⟩
  intro j m
  let l := max b (max j.number m)
  obtain ⟨a,t,e⟩ := (Sparse.infinite_iff A).mp inf (d l)
  have wide : b≤d l := (le_max_left _ _).trans (large l)
  obtain ⟨k,rfl⟩ := w _ t (wide.trans_lt e)
  have high : l≤k := by
    by_contra! f
    exact e.not_ge ((post k).trans (md.monotone f))
  have bigger : max b (max j.number m) ≤ d k := high.trans (large k)
  have block : Block A (d k) (y k) := by
    refine ⟨t,(h (d k)).1,(h (d k)).2,?_⟩
    intro u mem low upper
    obtain ⟨i,rfl⟩ := w _ mem ((le_max_left _ _).trans_lt (bigger.trans_lt low))
    have ge : k≤ i := by
      by_contra! f
      exact low.not_ge ((post i).trans (md.monotone f))
    by_cases z : i=k
    · exact congrArg y z
    have bad : d (k+1)<(y i).length := (md.monotone (by omega : k+1≤ i)).trans_lt (g i)
    exact (bad.not_ge upper).elim
  obtain ⟨n,u,v⟩ := fails block (j:=j) (by omega)
  exact ⟨n,by omega,v⟩

end
end KnotRoundTrip.Next.Printability
