import LiftWorlds

/-! A signature collision for the compiled public family, with a
single source x. Observation bounds are fixed before x. No program
is assumed to traverse a building or to allocate any specified cost. -/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests SecondExchange CheckedMenu
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def root (x : W) : Query := (x,[])
def publicWord (x : W) (a : Panel 5) (w : World) := wire (packed (root x)) (a (row w))

def promise (z : W) (w : World) :=
  fits z ∧ ∀ i, yes (source z,slot i z) ↔ i=row w

theorem root_yes (x : W) : yes (root x) ↔ x ∈ SAT.ThreeSAT.language := by
  rw [SAT.ThreeSAT.mem_language_iff_witness]
  exact ⟨fun ⟨w,t,_⟩ => ⟨w,t⟩,fun ⟨w,t⟩ => ⟨w,t,List.nil_prefix⟩⟩

theorem failure (ne : P≠NP) (f : Program) :
    ∃ x, yes (root x) ∧ ¬good f (root x) := by
  by_contra! all
  apply ne
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  have test : FPPred (fun z => z ∈ domain f) := exists_decisionFn_of_mem_P (poly f)
  apply (test.comp (mem_FP_pair id_mem_FP (constFn_mem_FP []))).of_iff
  intro x
  exact (agrees f (root x)).trans
    ((Iff.intro (sound f (root x)) (all x)).trans (root_yes x))

theorem promised {x : W} {A : Panel 5} (real : Realizes (root x) A) (w : World) :
    promise (publicWord x A w) w := by
  obtain ⟨p,h⟩ := real (row w)
  refine ⟨enough p,fun i => ?_⟩
  rw [publicWord,at_slot,source,wire,pairFst_pair,packed,pairFst_pair]
  exact h _

structure Common (F : ℕ → SAT.CNF) (k : ℕ) (x : W) (A : Panel 5) : Prop where
  sat : x ∈ SAT.ThreeSAT.language
  real : Realizes (root x) A
  raw : ∀ u v, signature k (publicWord x A u)=signature k (publicWord x A v)
  wrapped : Scene k (plan F (root x) A)

theorem transfer {F : ℕ → SAT.CNF} (fixed : Building F)
    {pick : Query → Panel 5} (chosen : Weaves pick)
    (k : ℕ) (S : Finset Program) :
    ∃ f : Program, ∀ x, yes (root x) → ¬good f (root x) →
      Common F k x (pick (root x)) ∧ miss S (root x) ∧
        dark S (root x) (pick (root x)) := by
  obtain ⟨j,h⟩ := lifting fixed k
  obtain ⟨f,cover⟩ := chosen (max j k) S
  refine ⟨f,fun x live unseen => ?_⟩
  obtain ⟨d,sq,a⟩ := cover (root x) live unseen
  have raw := lower_obs (le_max_right j k) sq.2.1
  refine ⟨⟨(root_yes x).mp live,sq.1,fun u v => raw (row u) (row v),?_⟩,d,a⟩
  exact h _ _ (SecondExchange.weaken (le_max_left _ _) sq)

theorem exact {F : ℕ → SAT.CNF} (fixed : Building F)
    {pick : Query → Panel 5} (chosen : Weaves pick) :
    (∀ k, ∃ x, Common F k x (pick (root x))) ↔ P≠NP := by
  constructor
  · intro h
    apply separated
    intro k
    obtain ⟨x,h⟩ := h k
    exact ⟨_,h.wrapped⟩
  · intro ne k
    obtain ⟨f,t⟩ := transfer fixed chosen k ∅
    obtain ⟨x,y,no⟩ := failure ne f
    exact ⟨x,(t x y no).1⟩

/-- If the landing input is the public wire z, a rule may inspect
ALL of z, not only its assigned finite-level observation. -/
def quick {I : Type} (f : W → I) := ∀ i, FPPred (fun z => f z=i)
def oneErase :=
  ∃ f : W → Door, quick f ∧ ∀ z w, promise z w → f z ≠ w.1

theorem omit_if (eq : P=NP) : oneErase := by
  let i := row (0,false)
  let j := row (0,true)
  let L := PNP.PrefixLanguage.language
  have easy : L ∈ P := eq.symm ▸ PNP.PrefixLanguage.mem_NP
  have read : FPPred (fun t => t ∈ L) := exists_decisionFn_of_mem_P easy
  have q (p : Id) : FPPred (fun z => yes (source z,slot p z)) :=
    (read.comp (mem_FP_pair source_fp (slot_fp p))).of_iff fun _ => mem_pairLang_pair _ _ _
  let left := fun z => yes (source z,slot i z) ∨ yes (source z,slot j z)
  let f : W → Door := fun z => if left z then 1 else 0
  refine ⟨f,fun t => ?_,fun z w ok => ?_⟩
  · have bit : FPPred left := (q i).or (q j)
    exact ((bit.and (FPPred.const ((1:Door)=t))).or
      (bit.not.and (FPPred.const ((0:Door)=t)))).of_iff (fun z => by
        by_cases a : left z <;> simp [f,a])
  · have law : left z ↔ w.1=0 := by
      change (_ ∨ _) ↔ _
      rw [ok.2,ok.2]
      simp only [i,j,row,Equiv.apply_eq_iff_eq]
      rcases w with ⟨a,b⟩
      cases b <;> simp [eq_comm]
    unfold f
    split
    · rename_i l;rw [law.mp l];decide
    · rename_i n;exact Ne.symm (mt law.mpr n)

theorem absorb {I : Type} [Fintype I] {f : W → I} (h : quick f) :
    Thread.Absorbed f := by
  have e (i : I) := (FixedTests.test_iff {z : W | f z=i}).mp (FPPred.mem_P (h i))
  choose k h using e
  refine ⟨Finset.univ.sup k,fun u v agree => ?_⟩
  have cap := (h (f v)).mono (Finset.le_sup (f:=k) (Finset.mem_univ (f v)))
  have hit : f u=f v ↔ f v=f v :=
    decide_eq_decide.mp (cap.constant_on_types agree)
  exact hit.mpr rfl

theorem one_erase_iff : oneErase ↔ P=NP := by
  refine ⟨?_,omit_if⟩
  rintro ⟨f,fast,safe⟩
  by_contra ne
  obtain ⟨F,R⟩ := build
  obtain ⟨A,w⟩ := uniform (m:=5) (by decide)
  obtain ⟨k,cap⟩ := absorb fast
  obtain ⟨x,c⟩ := (exact R w).mpr ne k
  let z := publicWord x (A (root x))
  let world : World := (f (z (0,false)),false)
  have h := cap (z world) (z (0,false)) (c.raw _ _)
  exact safe _ world (promised c.real _) h

end
end Elevator
#print axioms Elevator.transfer
#print axioms Elevator.exact
#print axioms Elevator.one_erase_iff
