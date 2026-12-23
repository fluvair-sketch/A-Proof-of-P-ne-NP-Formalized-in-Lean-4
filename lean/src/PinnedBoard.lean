import PinnedDiagonal

/-! Both panels use the same public root, the same diagonal certificate,
and the very same eight-slot transport law. Only which variable changes
with the last corner coordinate differs. -/
namespace BarrierRoundTrip.Pinned
open Complexity Complexity.SAT SecondExchange
open Weave.OddCube (Corner origin add add_left_cancel)
open PanelFormula (candidate)
open FixedTests (packed)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def make (c : Corner → W) : Panel 7 := fun i j => c (add (e.symm i) (e.symm j))
def mainPanel : Panel 7 := make candidate
def alternative : Panel 7 := make alternate

private theorem code_size {m : ℕ} (p : Pool m) (h : ∀ i, (p i).length = 8) :
    (code m p).length = 18*m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h,ih _ (fun i => h i.succ)];omega

theorem power (φ : CNF) {c : Corner → W} (len : ∀ i, (c i).length = 8) (i : Slot 7) :
    (wire (packed (root φ)) (make c i)).length+2 =
      2^(Nat.size (target (exact3 φ).encode.length)+1+2) := by
  rw [wire,packed,pair_length,pair_length,pair_length,
    code_size (m:=7) (fun j => make c i (some j)) (fun _ => len _),pow_add _ _ 2]
  have eq : (make c i none).length = 8 := len _
  have nil : (root φ).2.length = 0 := rfl
  have lo : (root φ).1.length + 38 = _ := length_power φ
  omega

theorem geom (φ : CNF) (c : Corner → W) (len : ∀ i, (c i).length = 8)
    (inj : Function.Injective c)
    (matchCol : ∀ z i j, signature 2 (pair z (c i)) = signature 2 (pair z (c j))) :
    Board.geometry 2 (root φ) (make c) := by
  refine ⟨?_,?_,?_,fun _ _ _ => matchCol _ _ _⟩
  · intro i
    refine ⟨8,?_,fun _ => ⟨List.nil_prefix,len _⟩⟩
    change 8 ≤ (out φ).encode.length+1
    rw [out_length];omega
  · intro i j
    unfold obs wire
    apply PowerCone.paired _ _ _ _ _ (power φ len i)
    exact Nat.add_right_cancel ((power φ len i).trans (power φ len j).symm)
  · intro i j t h
    have eq := congrArg (add (e.symm i)) (inj h)
    rw [add_left_cancel,add_left_cancel] at eq
    exact e.symm.injective eq

theorem main_geom (φ : CNF) : Board.geometry 2 (root φ) mainPanel :=
  geom φ candidate PanelFormula.length_candidate PanelFormula.injective PanelFormula.match2_any

theorem alt_geom (φ : CNF) : Board.geometry 2 (root φ) alternative := by
  apply geom φ alternate (fun _ => rfl)
  · exact fun i j h => (by decide : ∀ a b, alternate a = alternate b → a=b) i j h
  · intro z x y
    apply PairedCone.same
    refine ⟨rfl,show 8 % 2 = 0 by decide,?_⟩
    intro j odd
    by_cases short : j < 8
    · rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> rfl
    · rw [List.getElem?_eq_none (show (alternate x).length ≤ j from Nat.le_of_not_lt short),
          List.getElem?_eq_none (show (alternate y).length ≤ j from Nat.le_of_not_lt short)]

private theorem eq_zero (i j : Slot 7) :
    add (e.symm i) (e.symm j) = origin ↔ j=i :=
  (by decide : ∀ a b : Corner, add a b = origin ↔ b=a) (e.symm i) (e.symm j)
    |>.trans e.symm.injective.eq_iff

theorem alt_square (φ : CNF) (three : φ.Is3CNF) : Square 2 (root φ) alternative := by
  have g := alt_geom φ
  exact ⟨fun i => ⟨g.1 i,fun j => (live_alt φ three _).trans (eq_zero i j)⟩,g.2⟩

theorem main_square (φ : CNF) (three : φ.Is3CNF) :
    Square 2 (root φ) mainPanel ↔ ¬φ.Satisfiable := by
  constructor
  · intro sq sat
    have ok : LivePairs.yes (cell (root φ) mainPanel (e origin) (e switch)) := by
      simp only [cell,mainPanel,make,Equiv.symm_apply_apply]
      exact reopened φ sat
    have e' := e.injective (((sq.1 (e origin)).2 (e switch)).mp ok)
    exact (by decide : switch ≠ origin) e'
  · intro unsat
    have g := main_geom φ
    refine ⟨fun i => ⟨g.1 i,fun j => ?_⟩,g.2⟩
    apply (live_main φ three (add (e.symm i) (e.symm j))).trans
    rw [or_iff_left (fun h => unsat h.2),eq_zero]

theorem positive (φ : CNF) (three : φ.Is3CNF) :
    Board.diagonal (root φ) mainPanel (fun _ => easy) := by
  intro i
  refine ⟨constant_ok φ three,?_⟩
  change candidate (add (e.symm i) (e.symm i)) <+: easy
  rw [(eq_zero i i).mpr rfl]
  exact List.prefix_rfl

theorem reading (φ : CNF) (three : φ.Is3CNF) :
    total K15Code.f (truthRow (root φ) mainPanel) = if φ.Satisfiable then 0 else 1 := by
  by_cases sat : φ.Satisfiable
  · rw [ite_eq_left sat]
    let G := fun i j : Corner => decide (add i j = origin ∨ add i j = switch)
    have eq : truthRow (root φ) mainPanel = G := by
      funext i j
      simp only [truthRow,cell,mainPanel,make,Equiv.symm_apply_apply]
      apply decide_eq_decide.mpr
      exact (live_main φ three (add i j)).trans (by simp only [sat,and_true])
    have same (a b : Bool) : G (a,b,true) = G (a,b,false) := by
      funext ⟨x,y,z⟩
      apply decide_eq_decide.mpr
      cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide
    rw [eq]
    simp only [total,Weave.SharedFaces.all8,List.foldr_cons,List.foldr_nil,same,
      ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · rw [ite_eq_right sat]
    exact (spatial _ _ _ ((main_square φ three).mpr sat)).1

end
end BarrierRoundTrip.Pinned

#print axioms BarrierRoundTrip.Pinned.power
#print axioms BarrierRoundTrip.Pinned.alt_square
#print axioms BarrierRoundTrip.Pinned.main_square
#print axioms BarrierRoundTrip.Pinned.positive
#print axioms BarrierRoundTrip.Pinned.reading
