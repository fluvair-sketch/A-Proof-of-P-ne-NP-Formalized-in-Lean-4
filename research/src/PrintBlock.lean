import PrintCalls

/-! Protect both possible ways in which a deterministic solver
could deal with the next block. A positive prediction beyond the
old cutoff is defeated in a gap. Otherwise the new positive word
is missed by all runs on the relevant finite histories. -/
namespace KnotRoundTrip.Next.Printability
open Complexity
open BarrierRoundTrip.OracleCompile (Job Code)
open OracleControl (test time)
open Sparse (W rule oracle)
open scoped Classical
noncomputable section

def containsLength (A : Language) (n : ℕ) := ∃ v∈A, v.length=n
def target (A : Language) : Language := {x | containsLength A x.length}
def fired (m : ℕ) (j : Job) (F : Finset W) :=
  ∃ n>m, test j (oracle F) (rule n)=true

def reach (m : ℕ) (j : Job) (F : Finset W) :=
  if p : fired m j F then max p.choose (time j p.choose) else 0
def far (m : ℕ) :=
  max m ((menu m).sup fun j => (Sparse.window m).powerset.sup (reach m j))
def delay (n : ℕ) := max n ((menu n).sup (fun j => time j n))

theorem later {m : ℕ} {j : Job} {F : Finset W} (b : j.number≤m)
    (v : F⊆Sparse.window m) (h : fired m j F) :
    ∃ n>m, test j (oracle F) (rule n)=true ∧ n≤far m ∧ time j n≤far m := by
  have k : reach m j F≤far m := by
    refine (Finset.le_sup (f:=reach m j) (Finset.mem_powerset.mpr v)).trans ?_
    exact (Finset.le_sup (f:=fun i => (Sparse.window m).powerset.sup (reach m i))
      (entered b)).trans (le_max_right _ _)
  rw [reach,dite_eq_left h] at k
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,max_le_iff.mp k⟩

structure Block (A : Language) (m : ℕ) (y : W) : Prop where
  positive : y∈A
  new : far m<y.length
  hidden : y∉excluded m
  single : ∀ v∈A, m<v.length → v.length≤delay y.length → v=y

variable {A : Language} {m : ℕ} {y : W} {j : Job}

theorem Block.deep (h : Block A m y) : m < y.length :=
  (le_max_left _ _).trans_lt h.new
theorem Block.silent (h : Block A m y) {n} (a : m<n) (b : n≤far m) : ¬containsLength A n := by
  rintro ⟨w,l,rfl⟩
  have v : w.length < y.length := b.trans_lt h.new
  have e := h.single w l a (v.le.trans (le_max_left _ _))
  exact v.ne (congrArg List.length e)

theorem far_eq (h : Block A m y) {F : Finset W}
    (f : ∀ x, x∈F ↔ x∈A ∧ x.length≤m) (x : W)
    (short : x.length≤delay y.length) (ne : x≠y) : oracle F x = oracle A x := by
  refine decide_eq_decide.mpr ((f x).trans ?_)
  exact and_iff_left_of_imp (fun p =>
    le_of_not_gt fun l => ne (h.single x p l short))

def defeats (A : Language) (j : Job) (m : ℕ) :=
  ∃ n>m, ¬ (test j (oracle A) (rule n)=true ↔ containsLength A n)

theorem fails (h : Block A m y) (b : j.number≤m) : defeats A j m := by
  obtain ⟨F,s,f⟩ := Sparse.restriction A m
  by_cases p : fired m j F
  · obtain ⟨n,a,t,u,r⟩ := later b s p
    have q : test j (oracle F) (rule n)=test j (oracle A) (rule n) := by
      apply OracleControl.local_test
      intro x l
      rw [rule,List.length_replicate] at l
      have v := (l.trans_le r).trans h.new
      exact far_eq h f x (v.le.trans (le_max_left _ _))
        (fun e => v.ne (congrArg List.length e))
    exact ⟨n,a,fun w => h.silent a u (w.mp (q.symm.trans t))⟩
  have neg : test j (oracle F) (rule y.length)≠true := fun w => p ⟨_,h.deep,w⟩
  have q : test j (oracle F) (rule y.length)=test j (oracle A) (rule y.length) := by
    refine same_test j _ (fun i l => ?_)
    let x := atTime j (oracle F) y.length i
    have ne : x≠y := fun e => h.hidden ⟨j,entered b,F,Finset.mem_powerset.mpr s,i,l,e⟩
    have t : x.length≤ i+1 := by
      have o := (Sparse.at_time j.code (oracle F) (rule y.length) i).2.1
      unfold x atTime
      rw [Tape.length_oracleQuery];omega
    have v : time j y.length≤delay y.length :=
      (Finset.le_sup (f:=fun r => time r y.length) (entered (b.trans h.deep.le))).trans
        (le_max_right _ _)
    exact far_eq h f x ((t.trans l).trans v) ne
  exact ⟨y.length,h.deep,fun u => neg (q.trans (u.mpr ⟨y,h.positive,rfl⟩))⟩

end
end KnotRoundTrip.Next.Printability
