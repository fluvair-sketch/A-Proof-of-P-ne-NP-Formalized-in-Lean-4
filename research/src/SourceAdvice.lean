import ReserveUniform

/-! A single packing index may depend arbitrarily on the initial
source. All observations still have to work at every forced prefix
of that source. There is NO requirement on other prefixes. -/
namespace KnotRoundTrip.Next.Feasible.Source
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.PrefixLanguage (Live)
open PNP.Observation (BooleanClosed HasCommonBoundary)
open Spot.Ordered (obstruction)
open Reserve (width node guess errorAt)
open scoped Classical
noncomputable section

abbrev Query := W × W
def forced (x p : W) :=
  Live x p ∧ ¬ThreeSAT.Witness x p ∧ ∃ b : Bool, ¬Live x (p++[b])
def asks (x p : W) := node x p∈obstruction
def target : Set Query := {q | asks q.1 q.2}
def watches : Set (Set Query) :=
  {L | ∃ D∈P, ∃ m : Polynomial ℕ, ∀ x : W, ∃ i<m.eval (width x),
    ∀ p, forced x p → (pair (node x p) (guess i)∈D ↔ (x,p)∈L)}

theorem source (U : Language) : {t : Query | t.1∈U}∈watches := by
  let D : Language := {v | (pairSnd v).length=1}
  have p : D∈P := FPPred.mem_P (FPPred.eq (UnaryFn.length pairSnd_mem_FP) (UnaryFn.const 1))
  refine ⟨D,p,Polynomial.C 2,fun x => ?_⟩
  by_cases t : x∈U
  · exact ⟨1,by simp,fun _ _ => by simp [D,guess,t]⟩
  exact ⟨0,by simp,fun _ _ => by simp [D,guess,t]⟩

theorem read {A : Language} (u : A∈Reserve.tests) :
    {q : Query | node q.1 q.2∈A}∈watches := by
  obtain ⟨D,p,m,t⟩ := u
  refine ⟨D,p,m,fun x => ?_⟩
  obtain ⟨i,v,q⟩ := t (width x)
  exact ⟨i,v,fun p _ => q _ (Reserve.length _ _)⟩

theorem closed : BooleanClosed watches := by
  constructor
  · simpa using source ∅
  · rintro A ⟨D,d,p,h⟩
    refine ⟨Dᶜ,P_compl d,p,fun x => ?_⟩
    obtain ⟨i,u,t⟩ := h x
    exact ⟨i,u,fun y a => not_congr (t y a)⟩
  rintro A B ⟨D,d,p,h⟩ ⟨E,e,r,t⟩
  refine ⟨_,Reserve.pair_test d e p,p*r,fun x => ?_⟩
  obtain ⟨i,a,c⟩ := h x
  obtain ⟨j,b,f⟩ := t x
  obtain ⟨low,one,two⟩ := Reserve.product a b
  refine ⟨_,by rw [Polynomial.eval_mul];exact low,fun s l => ?_⟩
  have len : (node x s).length=width x := Reserve.length _ _
  simp only [Set.mem_inter_iff,Set.mem_preimage,Reserve.firstArg,Reserve.secondArg,
    pairFst_pair,pairSnd_pair,guess,List.length_replicate,len,one,two]
  exact and_congr (c _ l) (f _ l)

theorem combine {A B : Set Query} (p : A∈watches) (q : B∈watches) :
    A∪B∈watches := by
  have h := closed.compl_mem (closed.inter_mem (closed.compl_mem p) (closed.compl_mem q))
  rw [Set.union_eq_compl_compl_inter_compl]
  exact h

theorem marked {D : Language} {x i p : W} (e : errorAt D x i p) : forced x p := by
  obtain ⟨j,_,_,_,v,t,h⟩ := e.1
  exact ⟨v,t,_,h⟩

theorem required (sep : P≠NP) (m : ℕ) {L} (t : L∈watches) :
    ∃ x∈ThreeSAT.language, m≤x.length ∧ ∃ p, forced x p ∧ ¬ ((x,p)∈L ↔ asks x p) := by
  obtain ⟨D,h,q,v⟩ := t
  obtain ⟨x,u,b,r⟩ := Reserve.all_fail sep h q m
  obtain ⟨i,l,j⟩ := v x
  obtain ⟨p,w⟩ := r i l
  exact ⟨_,u,b,p,marked w,fun e => w.2.2 ((j p (marked w)).trans e)⟩

theorem logical :
    (target∈watches ↔ P=NP) ∧
    (HasCommonBoundary watches target ↔ PNP.ArithmeticTransfer.SourceTransfer) := by
  have h : target∈watches ↔ P=NP := by
    constructor
    · intro q;by_contra n
      obtain ⟨x,_,_,p,_,b⟩ := required n 0 q
      exact b Iff.rfl
    intro e
    exact read (Reserve.verdict.1.mpr e)
  rw [PNP.Observation.hasCommonBoundary_iff_notMem closed]
  exact ⟨h,(not_congr h).trans Positive.Lap.r1_strength.symm⟩

end
end KnotRoundTrip.Next.Feasible.Source
