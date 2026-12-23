import ApexKernel

/-! Each slot is an actual finite witness test, not just an
existence claim about total infinite assignments. The same applies
to the critical slot identified by K15. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def labelled (p q : Bool) (z : Bits) (s t h x y l : Bool) (w : Bits) :=
  ThreeSAT.Witness (emit p q z) w ∧ marks (Overall.Expand.inside z (Assignment.get w)) s t h x y l

theorem room (p q : Bool) (z : Bits) :
    8+Overall.N z<Chambers.width (formula p q z) := by
  let c : Clause := [⟨p,7⟩,.negVar 8,.pos 2]
  have v : c∈piece p q z := List.mem_append_left _
    (show c∈rules p q by simp [rules,c])
  have u : c.mapVar (·+Overall.N z)∈formula p q z :=
    List.mem_append_right _ (List.mem_map.mpr ⟨c,v,rfl⟩)
  have g : (Lit.negVar 8).mapVar (·+Overall.N z)∈c.mapVar (·+Overall.N z) :=
    List.mem_map.mpr ⟨_,show Lit.negVar 8∈c by simp [c],rfl⟩
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar g).trans (CNF.clause_maxVar_le_maxVar u)).trans
    (CNF.maxVar_le_encode_length _))

theorem finite :
    observes p q z s t h x y l ↔ ∃ w, labelled p q z s t h x y l w := by
  let φ := formula p q z
  have r := room p q z
  constructor
  · rintro ⟨a,g,k⟩
    let w := Assignment.ofFn (Chambers.width φ) a
    have f (i : ℕ) (h : i≤8) :
        Overall.Expand.inside z (Assignment.get w) i = Overall.Expand.inside z a i :=
      Assignment.ofFn_get _ (lt_of_le_of_lt (Nat.add_le_add_right h _) r)
    refine ⟨w,(Inside.Channel.truth (typed p q z) w).mpr ⟨(Assignment.ofFn_length _ _).le,?_⟩,?_⟩
    · unfold w
      rw [←CNF.evalTotal_get_internal,Filling.writes]
      exact (Chambers.full g).2
    rw [marks,f 7 (by decide),f 8 (by decide),f 3 (by decide),f 0 (by decide),
      f 1 (by decide),f 4 (by decide)]
    exact k
  rintro ⟨w,g,k⟩
  refine ⟨_,?_,k⟩
  rw [CNF.evalTotal_get_internal]
  exact ((Inside.Channel.truth (typed p q z) w).mp g).2

theorem fill_iff (g : Overall.clean z) :
    canFill p q z s ↔ ∃ w, labelled p q z s true true false false true w :=
  (highest g).symm.trans finite

end
end KnotRoundTrip.Next.Shore.Apex.Gate
