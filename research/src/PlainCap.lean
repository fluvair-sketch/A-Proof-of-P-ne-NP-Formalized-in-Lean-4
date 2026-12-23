import PlainPrice

/-! Test the exact boundary of the contradiction. A sanctioned negative
is counted only at an actual unpaired direct address, on the second lane.
It is an answer and not a fabricated positive witness. The input, raw
K15 value and the original two support sets never change. -/
namespace BarrierRoundTrip.Plain
open Complexity
open Stars (W vertex live)
open Thread (ports allowed Built marked Public)
open Weave.OddCube (Corner)
open TwistSeal (Rail)
open scoped Classical
noncomputable section

def completed (x y : W) (i : Corner) (d : W → Bool) (s : Bool) :=
  family x y i s ∪ ((ports x).filter fun a => s=true ∧ d a=true ∧ spare y a)
def adjusted (x y : W) (i : Corner) (d : W → Bool) (j : ℤ) : Rail :=
  fun s => decide (j=0) && decide ((completed x y i d s).card % 2=1)
def closedWith (x y : W) (i : Corner) (d : W → Bool) (n : ℕ) :=
  ∃ (v : FiberBalance.Rails) (r : ℤ → Bool), PlainSeal.closed n v ∧
    ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → ∀ s,
      ((v (j-1) s ^^ v j s) ^^ r j) = adjusted x y i d j s

theorem capacity {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) (s : Bool) :
    completed x y i d s = if d h then ports x else family x y i s := by
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  ext a
  simp only [completed,Finset.mem_union,Finset.mem_filter,spare_iff b.1,Thread.singleton b u]
  cases s
  · simp [(both b u i).1]
  · by_cases e : a=h
    · subst a;cases d h <;> simp [p,(both b u i).2]
    · cases d h <;> simp [e,(both b u i).2]

theorem adjusted_iff {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) :
    adjusted x y i d = if d h then (fun _ _ => false) else TwistSeal.charge := by
  have even : (ports x).card%2=0 := by
    rw [size_of_ports,Shores.span,show 2*x.length+6=2*x.length+5+1 by omega,
      Nat.pow_succ,Nat.mul_mod_left]
  cases c : d h
  · rw [ite_eq_right (by simp),← computed b i]
    funext j s;simp only [adjusted,capacity b u,c,Bool.false_eq_true,ite_false,input]
  · funext j s;simp [adjusted,capacity b u,c,even]

theorem closure_iff {x y h : W} (b : Built x y) (u : Shores.hole y h)
    (i : Corner) (d : W → Bool) (n : ℕ) :
    closedWith x y i d n ↔ d h=true := by
  rw [closedWith,adjusted_iff b u]
  by_cases c : d h=true
  · rw [ite_eq_left c]
    exact iff_of_true ⟨fun _ _ => false,fun _ => false,fun _ => rfl,fun _ _ _ _ => rfl⟩ c
  · rw [ite_eq_right c]
    exact iff_of_false (fun ⟨v,r,same,flow⟩ => PlainSeal.impossible n v r flow same) c

/-- Permission to print "no" must be correct at every used port.
Without this requirement the constant true permission works for free. -/
def truthful (x y : W) (d : W → Bool) := ∀ a ∈ ports x, d a=true → spare y a
def works (x y : W) (d : W → Bool) :=
  truthful x y d ∧ ∀ i n, closedWith x y i d n

theorem works_iff {x y : W} (b : Built x y) (d : W → Bool) :
    works x y d ↔ matching x y d := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  constructor
  · rintro ⟨honest,done⟩ a q
    have on := (closure_iff b u _ _ _).mp (done Weave.OddCube.origin 0)
    rw [marked,Thread.singleton b u]
    by_cases e : a=h
    · simp [e,on]
    · have no : d a ≠ true := fun hit => e ((Thread.singleton b u a).mp
        ((spare_iff b.1 a).mp (honest a q hit)))
      simp [e,no]
  · intro same
    have p := allowed.mpr ((b.2.1 _).mp u.1)
    exact ⟨fun a q yes => (spare_iff b.1 _).mpr (of_decide_eq_true ((same a q).symm.trans yes)),
      fun i n => (closure_iff b u _ _ _).mpr ((same h p).trans (decide_eq_true u))⟩

theorem per_input {x y : W} (b : Built x y) :
    ∃ d, Public d ∧ works x y (d x) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  refine ⟨fun _ a => decide (a=h),?_,(works_iff b _).mpr (fun a _ => ?_)⟩
  · exact (Board.eq_fp pairSnd_mem_FP (constFn_mem_FP h)).of_iff fun _ => decide_eq_true_iff.symm
  · exact decide_eq_decide.mpr (Thread.singleton b u a).symm

def Uniform (g : W → W) := ∃ d, Public d ∧ ∀ x, works x (g x) (d x)

theorem uniform_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Uniform g ↔ P = NP := by
  rw [← precise_iff fp ok]
  unfold Uniform Precise
  refine exists_congr fun d => and_congr_right fun _ => forall_congr' fun x => ?_
  rw [works_iff (ok x),← tight (ok x),amount (ok x)]
  exact and_congr_right fun _ => by omega

theorem obstruction (x y : W) (b : Built x y) (i : Corner) (n : ℕ) :
    (¬closedWith x y i (fun _ => false) n) ∧
    closedWith x y i (fun _ => true) n ∧
    ¬truthful x y (fun _ => true) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have v := Thread.partner b u
  refine ⟨fun f => Bool.false_ne_true ((closure_iff b u _ _ _).mp f),
    (closure_iff b u _ _ _).mpr rfl,fun yes => ?_⟩
  exact ((spare_iff b.1 _).mp (yes _ (allowed.mpr ((b.2.1 _).mp v.1)) rfl)).2 v.2

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.capacity
#print axioms BarrierRoundTrip.Plain.closure_iff
#print axioms BarrierRoundTrip.Plain.works_iff
#print axioms BarrierRoundTrip.Plain.per_input
#print axioms BarrierRoundTrip.Plain.uniform_iff
#print axioms BarrierRoundTrip.Plain.obstruction
