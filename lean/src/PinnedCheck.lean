import PinnedCodec
import PinnedBoard
import AllLevels

/-! Pin the panel and every one of the eight diagonal witnesses, using
a constant certificate independent of the SAT instance. Checking this
certificate is coNP-complete even though there is a fixed alternative
panel and a constant solution on every query in the reduction. -/
namespace BarrierRoundTrip.Pinned
open Complexity LivePairs FixedTests SecondExchange
open scoped Classical
noncomputable section

def z0 := Board.encode mainPanel (fun _ => easy)
def innerCheck := polyForallLang Board.inner (Board.check 2)
def fixed : Language := (fun x => pair x z0) ⁻¹' innerCheck

theorem fixed_iff (q : Query) : packed q ∈ fixed ↔
    Square 2 q mainPanel ∧ Board.diagonal q mainPanel (fun _ => easy) := by
  have atV (v : W) : pair (pair (packed q) z0) v ∈ Board.check 2 ↔
      Board.geometry 2 q mainPanel ∧ Board.diagonal q mainPanel (fun _ => easy) ∧
        Board.off q mainPanel v := by
    rw [Board.check_pair,Board.matrix,Board.original,z0,(Board.decoded _ _).1,
      (Board.decoded _ _).2,eq_self,true_and]
  change pair (packed q) z0 ∈ polyForallLang Board.inner (Board.check 2) ↔ _
  rw [mem_polyForallLang]
  constructor
  · intro ok
    obtain ⟨g,d,_⟩ := (atV []).mp (ok [] (Nat.zero_le _))
    refine ⟨⟨fun i => ⟨g.1 i,fun j => ⟨?_,?_⟩⟩,g.2⟩,d⟩
    · rintro ⟨w,e⟩
      have le : w.length ≤ q.1.length+1 := SAT.ThreeSAT.witness_length_le _ _ e.1
      have cap : w.length ≤ Board.inner.eval (pair (packed q) z0).length := by
        simp only [Board.inner,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
          packed,pair_length]
        omega
      exact (((atV w).mp (ok w cap)).2.2 i j).resolve_right (not_not.mpr e)
    · intro eq;subst j;exact ⟨_,d i⟩
  · rintro ⟨sq,d⟩ w _
    exact (atV w).mpr ⟨⟨fun i => (sq.1 i).1,sq.2⟩,d,fun i j =>
      or_iff_not_imp_left.mpr fun ne e => ne (((sq.1 i).2 j).mp ⟨_,e⟩)⟩

theorem inner_mem : innerCheck ∈ coNP := by
  rw [← CoLevel.pi_one,PiP_one]
  exact ⟨_,_,Board.check_P 2,rfl⟩

theorem fixed_mem : fixed ∈ coNP := by
  have fp : (fun x => pair x z0) ∈ FP := mem_FP_pair id_mem_FP (constFn_mem_FP _)
  exact mem_complClass.mpr (mem_NP_preimage fp (mem_complClass.mp inner_mem))

def input (z : W) := pair (instanceWord z) []
theorem input_fp : input ∈ FP := mem_FP_pair instance_fp (constFn_mem_FP _)

def promise (x : W) : Prop :=
  let q := Board.root x
  packed q = x ∧ Board.geometry 2 q mainPanel ∧
    Board.diagonal q mainPanel (fun _ => easy) ∧
    Square 2 q alternative ∧ Follow.Ext q easy

theorem free_of_promise {x : W} (ok : promise x) : x ∈ Board.language 2 :=
  ⟨ok.1,alternative,ok.2.2.2.1⟩

def value (x : W) := total K15Code.f (truthRow (Board.root x) mainPanel)

/-- The formula is public, the two panels and the diagonal proof are
fixed. No satisfaction test is used by the polynomial-time map. -/
theorem reduction (z : W) :
    promise (input z) ∧ (input z ∈ fixed ↔ z ∉ SAT.language) ∧
    value (input z) = if z ∈ SAT.language then 0 else 1 := by
  obtain ⟨φ,code,three⟩ := Lift.canonical z
  have eq : input z = packed (root φ) := by rw [input,instance_eq code];rfl
  have valid : z ∈ SAT.language ↔ φ.Satisfiable := by
    have t : z ∈ SAT.language ↔ SAT.ThreeSAT.reduction z ∈ SAT.ThreeSAT.language :=
      SAT.ThreeSAT.mem_language_iff_reduction_mem z
    rw [code,SAT.ThreeSAT.encode_mem_language_iff,and_iff_right three] at t
    exact t
  rw [eq,promise,Board.original,fixed_iff,value,Board.original,reading φ three,main_square φ three]
  have ok := positive φ three
  refine ⟨⟨rfl,main_geom φ,ok,alt_square φ three,constant_ok φ three,List.nil_prefix⟩,?_,?_⟩
  · rw [and_iff_left ok,valid]
  · simp only [valid]

theorem fixed_complete : coNPComplete fixed :=
  ⟨fixed_mem,SAT.NPHard_language.compl.of_reduction
    ⟨input,input_fp,fun z => (reduction z).2.1.symm⟩⟩

theorem inner_complete : coNPComplete innerCheck :=
  ⟨inner_mem,fixed_complete.2.of_reduction
    ⟨fun x => pair x z0,mem_FP_pair id_mem_FP (constFn_mem_FP _),fun _ => Iff.rfl⟩⟩

theorem no_change_iff : fixed ∈ NP ↔ NP = coNP := by
  refine ⟨fun np => ?_,fun e => e.symm ▸ fixed_mem⟩
  have sub : coNP ⊆ NP := by
    intro T t
    obtain ⟨f,fp,eq⟩ := fixed_complete.2 T t
    rw [show T = f ⁻¹' fixed from Set.ext eq]
    exact mem_NP_preimage fp np
  exact Set.Subset.antisymm (fun _ h => mem_complClass.mpr (sub (compl_mem_coNP_iff.mpr h))) sub

end
end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.fixed_iff
#print axioms BarrierRoundTrip.Pinned.reduction
#print axioms BarrierRoundTrip.Pinned.fixed_complete
#print axioms BarrierRoundTrip.Pinned.inner_complete
#print axioms BarrierRoundTrip.Pinned.no_change_iff
