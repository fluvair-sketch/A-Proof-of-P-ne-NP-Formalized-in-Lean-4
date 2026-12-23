import LiftGates

/-! Extend every public pre-address word by EVERY suffix up to a
prescribed length. All parent and both child reports still match.
After one longer common suffix, the resulting real forced parents
carry the old adaptive histories and the opposite Möbius phases.
No claim of continued public agreement after that suffix is used. -/
namespace Elevator.Context
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open PNP.TriangleSimulation (signature signature_finite)
open BalancedBlock (pack)
open scoped Classical
noncomputable section
variable {m : ℕ}

def plus (q : Query) (s : W) : Query := (q.1,q.2++s)
theorem plus_word (q : Query) (s : W) :
    packed (plus q s)=packed q++s := (List.append_assoc _ _ _).symm
theorem child_word (q : Query) (s : W) (d : Bool) :
    packed (child (plus q s) d)=packed q++(s++[d]) := by
  have a : packed (child (plus q s) d)=packed (plus q s)++[d] :=
    (List.append_assoc _ _ _).symm
  rw [a,plus_word,List.append_assoc (packed q)]

def past (k h : ℕ) (q r : Query) :=
  ∀ s : W, s.length ≤ h →
    EqualReturn.exposed k (plus q s)=EqualReturn.exposed k (plus r s)

theorem past_level (k h : ℕ) : ∃ l, ∀ q r : Query, view l q=view l r → past k h q r := by
  have e : Thread.Absorbed (fun z (s : ↥(words (h+1))) => signature k (z++s.val)) := by
    apply Thread.collect
    intro s
    exact FixedTests.modulus (Cobham.appendFn_mem_FP id_mem_FP (constFn_mem_FP s.val)) k
  obtain ⟨l,p⟩ := e
  refine ⟨l,fun q r seen s short => ?_⟩
  have all := p (packed q) (packed r) seen
  refine Prod.ext ?_ (funext fun d => ?_)
  · change signature k (packed (plus q s))=signature k (packed (plus r s))
    rw [plus_word,plus_word]
    exact congrFun all ⟨s,covered _ _ (by omega)⟩
  · change signature k (packed (child (plus q s) d))=signature k (packed (child (plus r s) d))
    rw [child_word,child_word]
    exact congrFun all ⟨s++[d],covered _ _ (by simpa using short)⟩

structure Delayed (k h : ℕ) (j : Fin m) (X : World → Layout m) : Prop where
  column : ∀ w, X w j=w
  geometry : ∀ u v, EqualReturn.Physical (before (X u)) (before (X v))
  history : ∀ u v, past k h (before (X u)) (before (X v))
  suffix : ∀ b, h<(pack (extra j b)).length ∧
    (pack (extra j b)).length ≤ (before (X (0,false))).2.length ∧
    ∀ w, packed (line X j w b)=packed (before (X w)) ++ pack (extra j b)
  real : Scene 0 (line X j)
  obstruction : locked (line X j) Set.univ

theorem delayed (k h N : ℕ) :
    ∃ m≥N, ∃ j : Fin m, ∃ X : World → Layout m, Delayed k h j X := by
  obtain ⟨l,g⟩ := past_level k h
  obtain ⟨out,q⟩ := signature_finite l
  let Y := ↥out.toFinset
  let r := Fintype.card Y
  let n := 5*r+N+h+2
  let f (x : Layout n) : Y := ⟨view l (before x),List.mem_toFinset.mpr (q _)⟩
  obtain ⟨j,X,e,all⟩ := full_column f (large_enough r n (by dsimp only [n];omega))
  have ready := scene e
  refine ⟨n,by dsimp only [n];omega,j,X,e,fun u v => before_phys _ _,?_,?_,ready,?_⟩
  · intro u v
    exact g _ _ (congrArg Subtype.val (all u v))
  · intro b
    refine ⟨?_,?_,fun w => append (X w) j b⟩
    · simp only [BalancedBlock.length,extra,address,List.length_append,List.length_ofFn]
      dsimp only [n]
      omega
    · simp only [BalancedBlock.length,extra,address,List.length_append,List.length_ofFn,before,faces]
      dsimp only [n]
      omega
  · exact (lock_iff ready _).mpr ⟨(0,false),Set.subset_univ _⟩

end
end Elevator.Context
#print axioms Elevator.Context.past_level
#print axioms Elevator.Context.delayed
