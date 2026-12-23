import ReleaseData
import StaticComplete

/-! Same input type. With the panel released a certificate consists of
a valid address and some true board, possibly not the designated one.
This task is NP-complete, even though it becomes constant on the image
of the second-level reduction. -/
namespace BarrierRoundTrip.Release
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange
open PanelFormula (candidate)
open Weave.OddCube (Corner origin add add_left_cancel)
open scoped Classical
noncomputable section

private theorem same {a : W} (even : a.length%2=0) (z : W) (x y : Corner) :
    view 2 (z,candidate x++a) = view 2 (z,candidate y++a) := by
  apply PairedCone.same
  change PairedCone.Alternate (candidate x++a) (candidate y++a)
  refine ⟨by simp only [List.length_append,PanelFormula.length_candidate],
    by rw [List.length_append,PanelFormula.length_candidate];omega,?_⟩
  intro j odd
  by_cases lt : j < 8
  · rw [List.getElem?_append_left (lt.trans_eq (Static.first.1 x).symm),
      List.getElem?_append_left (lt.trans_eq (Static.first.1 y).symm)]
    exact Static.first.2.2 _ _ _ odd
  · rw [List.getElem?_append_right ((Static.first.1 x).trans_le (Nat.le_of_not_gt lt)),
        List.getElem?_append_right ((Static.first.1 y).trans_le (Nat.le_of_not_gt lt)),
        Static.first.1,Static.first.1]

private theorem pool_len {d m : ℕ} (p : Pool m) (h : ∀ i, (p i).length = d) :
    (code m p).length = (2*d+2)*m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h,ih _ (fun i => h i.succ),Nat.mul_succ];omega

private theorem wire_size (φ : CNF) (a : W) (len : a.length = width φ.encode.length)
    (i : Slot 7) :
    (wire (packed (root φ)) (Static.main a i)).length + 2 =
      2^(Nat.size (Static.target (front φ).encode.length (width φ.encode.length)) + 2 + 2) := by
  rw [Static.main,wire,packed,pair_length,pair_length,pair_length,
    pool_len (m:=7) (fun j => Static.rows candidate a i (some j))
      (fun j => Static.row_length Static.first a i (some j)),
    Static.row_length Static.first,Nat.pow_add _ _ 2,← power]
  unfold root
  dsimp only [List.length_nil]
  omega

private theorem eq_zero (i j : Slot 7) :
    add (e.symm i) (e.symm j) = origin ↔ j=i :=
  ((by decide : ∀ a b : Corner, add a b = origin ↔ b=a) (e.symm i) (e.symm j)).trans
    e.symm.injective.eq_iff

theorem square (φ : CNF) (a : W) (len : a.length = width φ.encode.length)
    (ok : ThreeSAT.Witness (body φ).encode (Pinned.easy++a)) :
    Square 2 (root φ) (Static.main a) ∧ Static.positive (root φ) a := by
  have diag : Static.positive (root φ) a := by
    intro i
    refine ⟨ok,?_⟩
    change (candidate (add (e.symm i) (e.symm i)) ++ a) <+: Pinned.easy ++ a
    rw [(eq_zero i i).mpr rfl]
    exact List.prefix_rfl
  have even : a.length % 2=0 := by rw [len,width];omega
  refine ⟨⟨?_,?_,?_,fun _ _ _ => same even _ _ _⟩,diag⟩
  · intro i
    refine ⟨⟨8+a.length,by rw [len];exact room φ,
      fun j => ⟨List.nil_prefix,Static.row_length Static.first a i j⟩⟩,fun j => ⟨?_,?_⟩⟩
    · rintro ⟨w,hw,t,rfl⟩
      have head := (necessary φ _ hw).1
      unfold Static.main Static.rows Pinned.make at head
      rw [List.append_assoc] at head
      exact (eq_zero i j).mp (PanelFormula.eval_forced _ _ head)
    · intro eq;subst j;exact ⟨_,diag i⟩
  · intro i j
    have first := wire_size φ a len i
    have second := wire_size φ a len j
    unfold obs wire
    exact PowerCone.paired _ _ _ (Nat.add_right_cancel (first.trans second.symm)) _ first
  · exact (Static.geometry Static.first φ a even).2.2.1

theorem typed (φ : CNF) (three : φ.Is3CNF) :
    pair (body φ).encode (List.replicate (width φ.encode.length) true) ∈ Static.released ↔
      φ.encode ∈ ThreeSAT.language := by
  let m := width φ.encode.length
  let y := pair (body φ).encode (List.replicate m true)
  have base : Static.base y = root φ := by simp only [Static.base,y,pairFst_pair];rfl
  constructor
  · rintro ⟨a,valid,_⟩
    have diag : Static.positive (Static.base y) a := valid.2.2
    rw [base] at diag
    exact (ThreeSAT.encode_mem_language_iff _).mpr ⟨three,(necessary _ _ (diag none).1).2⟩
  · intro hit
    obtain ⟨a,len,ok⟩ := diagonal φ three hit
    obtain ⟨sq,diag⟩ := square φ a len ok
    change ∃ b, Static.valid y b ∧ packed (Static.base y) ∈ Board.language 2
    refine ⟨a,?_,?_⟩
    · rw [Static.valid,base]
      refine ⟨?_,⟨fun i => (sq.1 i).1,sq.2⟩,diag⟩
      simp only [y,pairFst_pair,len,m]
    · rw [base,Board.packed_iff]
      exact ⟨_,sq⟩

theorem decision_slice (z : W) :
    (z ∈ SAT.language → encode z ∈ Static.named) ∧
    (∀ a, Static.valid (encode z) a → z ∈ SAT.language) := by
  obtain ⟨φ,code,three⟩ := Lift.canonical z
  have t : z ∈ SAT.language ↔ ThreeSAT.reduction z ∈ ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  rw [t,code,encoded code]
  let y := pair (body φ).encode (List.replicate (width φ.encode.length) true)
  have base : Static.base y = root φ := by simp only [Static.base,y,pairFst_pair];rfl
  constructor
  · intro hit
    obtain ⟨a,len,ok⟩ := diagonal φ three hit
    obtain ⟨sq,diag⟩ := square φ a len ok
    change ∃ b, Static.valid y b ∧ Square 2 (Static.base y) (Static.main b)
    rw [base]
    refine ⟨a,?_,sq⟩
    rw [Static.valid,base]
    refine ⟨?_,⟨fun i => (sq.1 i).1,sq.2⟩,diag⟩
    simp only [y,pairFst_pair,len]
  · intro a valid
    have diag : Static.positive (Static.base y) a := valid.2.2
    rw [base] at diag
    exact (ThreeSAT.encode_mem_language_iff _).mpr ⟨three,(necessary _ _ (diag none).1).2⟩

theorem complete : NPComplete Static.released := by
  refine ⟨Static.released_np,SAT.NPHard_language.of_reduction ⟨encode,emit,fun z => ?_⟩⟩
  obtain ⟨φ,code,three⟩ := Lift.canonical z
  have t : z ∈ SAT.language ↔ ThreeSAT.reduction z ∈ ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem z
  rw [t,code,encoded code,typed φ three]

theorem recompile {H : Language} (hard : Static.Complete H) :
    H ≤ₚ Static.released ↔ NP = coNP := by
  constructor
  · rintro ⟨f,fp,eq⟩
    apply (Static.collapse_iff hard).mp
    rw [show H = f ⁻¹' Static.released from Set.ext eq]
    exact mem_NP_preimage fp complete.1
  · exact fun h => complete.2 _ ((Static.collapse_iff hard).mpr h)

end
end BarrierRoundTrip.Release

#print axioms BarrierRoundTrip.Release.square
#print axioms BarrierRoundTrip.Release.typed
#print axioms BarrierRoundTrip.Release.complete
#print axioms BarrierRoundTrip.Release.recompile
