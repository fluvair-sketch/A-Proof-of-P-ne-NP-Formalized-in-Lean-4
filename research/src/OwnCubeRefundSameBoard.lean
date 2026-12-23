import OwnCubeRefundBoth

/-! All of the inexpensive bit comparisons can be read on the very
same guarded 3-CNF as the SAT-dependent transition. Close their
last bit first. No independently chosen formula is needed. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

open Complexity.SAT
open PNP.PrefixLanguage (Live)
variable {p : Bits} {n E : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (x : Input n)

theorem close_flag {φ : CNF} (syntaxOK : φ.Is3CNF) (a : Bits) (lenA : a.length=n+n) :
    Live (Switch.board P φ).encode ((tape P x++a)++[false]) ↔ Valid x a := by
  have sizeA : (tape P x++a).length=Switch.key p n := by
    rw [List.length_append,IndexSAT.size,lenA,Switch.key]
  constructor
  · rintro ⟨w,⟨⟨ψ,e,_,yes⟩,_⟩,rest,full⟩
    have eq := CNF.encode_injective e
    subst ψ
    subst w
    rw [List.append_assoc _ [false] rest,List.append_assoc,Switch.holds] at yes
    have shut : Assignment.get (tape P x++(a++([false]++rest))) (Switch.key p n)≠true := by
      rw [←List.append_assoc,←Switch.at_cut,List.drop_left' sizeA]
      simp [Assignment.get]
    have ok := (valid_eval P x _).mpr (yes.1.resolve_right shut)
    rw [←List.append_assoc] at ok
    exact (valid_eval P x a).mp (hereditary P ⟨_,rfl⟩ ok)
  intro good
  have old := (valid_eval P x _).mpr good
  have still : CNF.eval ((tape P x++a)++[false]) (IndexSAT.formula P)=true :=
    (CNF.eval_append_replicate_false _ 1 _).trans old
  have fixed : CNF.eval [false] (Guard.out φ)=true :=
    (CNF.eval_append_replicate_false [] 1 _).trans (Guard.empty_eval _ syntaxOK _)
  refine Switch.extendible (Switch.legal P φ) ?_ (List.prefix_refl _) ?_
  · rw [List.length_append,List.length_singleton,sizeA]
    exact Nat.succ_le_succ (Switch.enough P φ)
  rw [List.append_assoc,Switch.holds]
  rw [List.append_assoc] at still
  exact ⟨.inl ((valid_eval P x _).mp still),by rw [←List.append_assoc,List.drop_left' sizeA];exact fixed⟩

def query (i : Fin n) :=
  s.reader.answers (Switch.encode P z) ((tape P x++probe i)++[false])

theorem bit_read (i : Fin n) : query s P z x i=x i := by
  have bound : (probe i).length=n+n := by simp [probe,flags]
  apply Bool.eq_iff_iff.mpr
  rw [query,s.correct,Switch.printed,close_flag P x (Switch.canonical z).1 _ bound,
    ←valid_live P x _ bound.le,test_one]

theorem actual_factor (f : Slot E → Input n) (b : Fin (4*E) → Fin n) (a : Fin (4*E)) (i j) :
    test s P f b a i j =
      if query s P z (f i) (b a)=query s P z (f j) (b a) then 1 else 0 := by
  simp only [test,Matrix.of_apply,bit,IndexSAT.one,bit_read]

theorem same_table {T : Finset Bits} {F : Bits → Bits}
    (f : Slot E → Input n) (b : Fin (4*E) → Fin n)
    (sel : Selected s P F T z f b) :
    multiply s P f b = answers s P z f (n+n+1) ∧
    driver s P z f = answers s P z f (n+n)+answers s P z f (n+n)-multiply s P f b := by
  have eq := (product s P f b sel).trans (final s P z f sel.matching.distinct).symm
  exact ⟨eq,by rw [eq,formula_driver]⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.close_flag
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.bit_read
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.actual_factor
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.same_table
