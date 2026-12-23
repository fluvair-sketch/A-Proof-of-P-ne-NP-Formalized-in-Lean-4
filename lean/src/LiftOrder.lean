import LiftJump
import LiftSeam

/-! The order of the two choices matters. Each fixed FP suffix rule
on the original word has a sufficient public level. No single such
level anticipates every suffix. An arbitrary finite list of those
rules can be included before choosing the common address. -/
namespace Elevator.Context
open Complexity LivePairs LiveFork FixedTests CheckedMenu
open BarrierRoundTrip
open BalancedBlock (pack)
open PNP.TriangleSimulation (signature signature_refines)
open scoped Classical
noncomputable section
variable {m k h l : ℕ} {X : World → Layout m} {j : Fin m}

theorem lower_delay (a : Delayed l h j X) (le : k≤l) : Delayed k h j X := by
  refine ⟨a.column,a.geometry,?_,a.suffix,a.real,a.obstruction⟩
  intro u v t ht
  have eq := a.history u v t ht
  exact Prod.ext (LivePairs.lower le (congrArg Prod.fst eq))
    (funext fun d => LivePairs.lower le (congrFun (congrArg Prod.snd eq) d))

def extend (g : Program) (x : W) := x ++ g.val x
def initial (X : World → Layout m) (u : World) := packed (before (X u))
theorem fixed_right (g : Program) (k : ℕ) :
    ∃ l, ∀ x y, signature l x=signature l y →
      signature k (extend g x)=signature k (extend g y) :=
  FixedTests.modulus (Cobham.appendFn_mem_FP id_mem_FP g.property) k

def forecast (k : ℕ) (S : Finset Program) (X : World → Layout m) :=
  ∀ g∈S, ∀ u v, signature k (extend g (initial X u))=signature k (extend g (initial X v))

theorem anticipate (k h N : ℕ) (S : Finset Program) :
    ∃ m≥N, ∃ j : Fin m, ∃ X : World → Layout m, Delayed k h j X ∧ forecast k S X := by
  have e : Thread.Absorbed (fun x (s : ↥S) => signature k (extend s.val x)) :=
    Thread.collect fun i => fixed_right i.val k
  obtain ⟨l,r⟩ := e
  obtain ⟨m,p,j,X,a⟩ := delayed (max k l) h N
  refine ⟨m,p,j,X,lower_delay a (le_max_left _ _),fun g hg u v => ?_⟩
  have eq := congrArg Prod.fst (a.history u v [] (by simp))
  simp only [plus,List.append_nil] at eq
  have z : view l (before (X u))=view l (before (X v)) :=
    LivePairs.lower (le_max_right _ _) eq
  exact congrFun (r _ _ z) ⟨g,hg⟩

def distinct (k : ℕ) (X : World → Layout m) (j : Fin m) :=
  ∀ b, Function.Injective (fun w => view k (line X j w b))

theorem one_guess {S : Finset Program} (a : Delayed k h j X) (prior : forecast k S X)
    (now : distinct k X j) (g : Program) (hg : g∈S) (b : Spec) (u v : World)
    (p : g.val (initial X u)=pack (extra j b)) (q : g.val (initial X v)=pack (extra j b)) : u=v := by
  have seen := prior _ hg u v
  rw [extend,extend,p,q] at seen
  apply now b
  change signature k (packed (line X j u b))=signature k (packed (line X j v b))
  rw [(a.suffix b).2.2 u,(a.suffix b).2.2 v]
  exact seen

theorem order :
    ∃ k₀, ∀ k≥k₀, ∀ h N : ℕ, ∀ S : Finset Program,
      ∃ m≥N, ∃ j : Fin m, ∃ X : World → Layout m,
        Delayed k h j X ∧ forecast k S X ∧ distinct k X j ∧
        (∀ b, ∃ n w, Jump k h X j b n w) ∧
        ∀ g∈S, ∀ b u v, g.val (initial X u)=pack (extra j b) →
          g.val (initial X v)=pack (extra j b) → u=v := by
  obtain ⟨k₀,r⟩ := recover
  refine ⟨k₀,fun k le h N S => ?_⟩
  obtain ⟨m,p,j,X,a,z⟩ := anticipate k h N S
  have now : distinct k X j := by
    intro b u v eq
    have same : view k (finalQ (X u) j b)=view k (finalQ (X v) j b) := eq
    exact (a.column u).symm.trans ((r _ _ _ _ _ _ _ (LivePairs.lower le same)).trans (a.column v))
  exact ⟨m,p,j,X,a,z,now,fun b => make_jump a b (now b),one_guess a z now⟩

/-- This *one* total P predicate on the joined word returns the
two-cut label. The first door and retry policy are then fixed. -/
theorem one_after :
    ∃ c : W → Bool, quick c ∧ ∀ m, ∀ x : Layout m, ∀ j : Fin m,
      let z := packed (finalQ x j (test Seam.label))
      c z=Seam.label (x j) ∧ wins (Seam.policy (c z)) (x j) := by
  let c := fun z => decide (answer z)
  have q : quick c := by
    obtain ⟨l,p⟩ := (FixedTests.test_iff {z | answer z}).mp (FPPred.mem_P answer_fp)
    apply quick_of_read
    refine ⟨l,fun x y eq => ?_⟩
    exact decide_eq_decide.mpr (show answer x ↔ answer y from
      decide_eq_decide.mp (p.constant_on_types eq))
  refine ⟨c,q,fun n x j => ?_⟩
  have d := correct x j (test Seam.label)
  rw [named] at d
  have e : c (packed (finalQ x j (test Seam.label)))=Seam.label (x j) := by
    apply Eq.trans (b:=decide (Seam.label (x j)=true)) (decide_eq_decide.mpr d)
    cases Seam.label (x j) <;> rfl
  exact ⟨e,by rw [e];exact Seam.route _⟩

theorem before_bits (s : ℕ) (f : Layout m → Fin s → Bool) (p : online f) :
    6^m ≤ 2^s * 4^m := by simpa [Fintype.card_fun] using bits p

end
end Elevator.Context
#print axioms Elevator.Context.fixed_right
#print axioms Elevator.Context.order
#print axioms Elevator.Context.one_after
#print axioms Elevator.Context.before_bits
