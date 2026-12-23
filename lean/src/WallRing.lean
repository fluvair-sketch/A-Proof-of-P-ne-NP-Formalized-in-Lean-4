import WallFormula

/-! The local branch and the common header are tested on the
same actual formula, including the original K15 scalar. Every
two-bit address is legal and every diagonal has a real witness. -/
namespace Elevator.Wall
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner origin add)
open PanelFormula (candidate)
open KnotRoundTrip.Next
open scoped Classical
noncomputable section

theorem pool {m d : ℕ} (p : Pool m) (h : ∀ i, (p i).length=d) :
    (code m p).length=(2*d+2)*m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code,pair_length,h,ih _ (fun i => h i.succ),Nat.mul_succ];omega

theorem row_power (φ : CNF) (a : W) (len : a.length=2) (i : Circuit.I) :
    (SecondExchange.wire (packed (sealAt φ)) (Static.main a i)).length+2 =
      2^(Nat.size (Static.target (body φ).encode.length 2)+2+2) := by
  rw [Static.main,SecondExchange.wire,packed,pair_length,pair_length,pair_length,
    pool (m:=7) (fun j => Static.rows candidate a i (some j))
      (fun j => Static.row_length Static.first a i (some j)),
    Static.row_length Static.first,len,Nat.pow_add _ _ 2,← power]
  unfold sealAt
  dsimp only [List.length_nil]
  omega

theorem length_slot (φ : CNF) : 8+2 ≤ (complete φ).encode.length+1 := by rw [length];omega

theorem geometry (φ : CNF) (a : W) (len : a.length=2) :
    Board.geometry 2 (sealAt φ) (Static.main a) := by
  have other := Static.geometry Static.first φ a (by rw [len])
  refine ⟨fun i => ⟨8+a.length,?_,fun j => ⟨List.nil_prefix,Static.row_length Static.first a i j⟩⟩,
    ?_,other.2.2.1,?_⟩
  · rw [len];exact length_slot φ
  · intro i j
    have left := row_power φ a len i
    have right := row_power φ a len j
    unfold obs wire
    exact PowerCone.paired _ _ _ (Nat.add_right_cancel (left.trans right.symm)) _ left
  · intro i j t
    apply PairedCone.same
    have l := Static.row_length Static.first a i t
    have h := Static.row_length Static.first a j t
    refine ⟨l.trans h.symm,by change (Static.rows candidate a i t).length%2=0;rw [l,len],?_⟩
    intro k odd
    change (candidate (add (e.symm i) (e.symm t))++a)[k]?=(candidate (add (e.symm j) (e.symm t))++a)[k]?
    by_cases p : k<8
    · rw [List.getElem?_append_left (by rw [PanelFormula.length_candidate];exact p),
        List.getElem?_append_left (by rw [PanelFormula.length_candidate];exact p)]
      exact Static.first.2.2 _ _ _ odd
    · rw [List.getElem?_append_right (by rw [PanelFormula.length_candidate];omega),
        List.getElem?_append_right (by rw [PanelFormula.length_candidate];omega),
        PanelFormula.length_candidate,PanelFormula.length_candidate]

variable {k : ℕ} (u v : Inside.Data k)
theorem base : Static.base (input u v)=sealAt (src u v) := by
  simp only [Static.base,input,board,pairFst_pair,sealAt]

theorem valid_iff (a : W) : Static.valid (input u v) a ↔ a.length=2 := by
  constructor
  · intro h
    have e := Stars.address_length (show Stars.vertex (input u v) a from h.1)
    rw [input,board,pairSnd_pair] at e
    exact e.symm
  · intro len
    rw [Static.valid,base]
    refine ⟨?_,geometry _ _ len,fun i => ⟨empty_arm _ _ _ len,?_⟩⟩
    · rw [input,board,pairFst_pair,len];rfl
    · change (candidate (add (e.symm i) (e.symm i))++a) <+: Pinned.easy++a
      rw [(Cut.corners _ _).1.mpr rfl];exact List.prefix_rfl

theorem rows {a : W} (len : a.length=2) (i j : Corner) :
    yes (cell (Static.base (input u v)) (Static.main a) (e i) (e j)) ↔
      j=i ∨ j=Cut.mate i ∧ u≠v := by
  rw [base]
  simp only [cell,Static.main,Static.rows,Pinned.make,Equiv.symm_apply_apply]
  exact (address_truth _ _ _ len (add i j)).trans
    (or_congr (Cut.corners i j).1 (and_congr_left fun _ => (Cut.corners i j).2))

theorem informative {a : W} (len : a.length=2) :
    Circuit.twoSides (input u v) a ↔ u≠v := by
  have s := (valid_iff u v a).mpr len
  constructor
  · intro both
    obtain ⟨w,⟨i,j,p⟩,t⟩ := both true
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases (rows u v len i j).mp ⟨w,p⟩ with eq|hit
    · subst j
      exact (Bool.false_ne_true (((Circuit.position s _ _ p).mpr rfl).symm.trans t)).elim
    · exact hit.2
  · intro diff b
    cases b with
    | false => exact Circuit.base_seen s
    | true =>
      obtain ⟨w,p⟩ := (rows u v len origin (Cut.mate origin)).mpr (Or.inr ⟨rfl,diff⟩)
      refine ⟨w,⟨_,_,p⟩,?_⟩
      cases h : Circuit.phase w with
      | true => rfl
      | false => exact (Cut.mate_free origin (e.injective ((Circuit.position s _ _ p).mp h))).elim

theorem address (a : W) (len : a.length=2) :
    Circuit.completeAt (input u v) a ↔ u=v := by
  rw [(Circuit.at_address ((valid_iff u v _).mpr len)).1,informative u v len,not_ne_iff]

theorem language : input u v∈Circuit.closed ↔ u=v := by
  constructor
  · rintro ⟨a,h⟩;exact (address u v a ((valid_iff u v _).mp h.1)).mp h
  · intro same;exact ⟨_,(address u v [false,false] rfl).mpr same⟩

theorem value (a : W) (len : a.length=2) :
    Static.value (Static.base (input u v)) a = if u=v then 1 else 0 := by
  by_cases eq : u=v
  · have sq := ((Circuit.named_at _ _).mp ((address u v a len).mpr eq)).2
    rw [ite_eq_left eq]
    exact (spatial _ _ _ sq).1
  · rw [ite_eq_right eq,Static.value]
    let B := fun i j : Corner => decide (j=i ∨ j=Cut.mate i)
    have law : truthRow (Static.base (input u v)) (Static.main a)=B := by
      funext i j
      apply decide_eq_decide.mpr
      exact (rows u v len i j).trans (by simp [eq])
    have paired (x y : Bool) : B (x,y,true)=B (x,y,false) := by
      funext ⟨i,j,d⟩
      apply decide_eq_decide.mpr
      cases x <;> cases y <;> cases i <;> cases j <;> cases d <;> decide
    rw [law]
    simp only [total,Weave.SharedFaces.all8,List.foldr_cons,List.foldr_nil,paired,
      ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

end
end Elevator.Wall
#print axioms Elevator.Wall.valid_iff
#print axioms Elevator.Wall.language
#print axioms Elevator.Wall.value
