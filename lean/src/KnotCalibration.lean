import KnotReader

/-! Two small controls. The literal row exchange obtained by the
project's calibration reverses the shear. It cannot be silently
counted as a third instance of the same crossing. Also two YES
prefixes may have equal price statistic but unequal link supports. -/
namespace KnotRoundTrip.Calibration
open VerifierLift VerifierLift.Aligned
open VerifierLift.Lattice (Cube)
open VerifierLift.Orbit (Sq)
open KnotRoundTrip.Shear
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {I D : Type} [Fintype I]

def applyS (R : Sq I) (v : Wire I × Wire I) := S R v.1 v.2

theorem conjugate (R : Sq I) (v : Wire I × Wire I) :
    (applyS R v.swap).swap=applyS (-R) v := by
  rcases v with ⟨x,y⟩
  simp [applyS,S,Matrix.neg_mulVec,Matrix.mulVec_sub]
  abel

theorem mixed (R : Sq I) (v : Wire I × Wire I) :
    applyS R (applyS R v).swap=v.swap := by
  have h := conjugate R (applyS R v)
  rw [show applyS (-R) (applyS R v)=v from inverse R _ _] at h
  simpa only [Prod.swap_swap] using congrArg Prod.swap h

theorem exchange_on [Fintype D] [DecidableEq D] [DecidableEq I] (v : Wire I × Wire I) :
    (swapM D I).mulVec (wires D v)=wires D v.swap := by
  have m (i) : (swapM D I).mulVec (wires D v) i=wires D v (exchange i) := by
    simp [Matrix.mulVec,dotProduct,swapM]
  funext i
  rw [m]
  rcases i with d|⟨j,b⟩
  · rfl
  · cases b <;> rfl

theorem together (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
    (v : Wire I × Wire I) :
    let T := Pencil.encode D (1 : Sq I)
    let F := T Pencil.c
    let P := Reflect.across T Pencil.c
    P * P=1 ∧ F.mulVec (P.mulVec (F.mulVec (wires D v)))=wires D v.swap := by
  have h := (Reflect.values D I).2.2
  dsimp only
  rw [h,swap_square]
  refine ⟨rfl,?_⟩
  have act (w : Wire I × Wire I) :
      (Pencil.encode D (1 : Sq I) Pencil.c).mulVec (wires D w)=wires D (applyS 1 w) :=
    on_tensor _ _ _ _
  rw [act,exchange_on,act,mixed]

theorem at_bit (d : ℕ) :
    PairThreshold.T d True Pencil.c = Pencil.encode (Fin d) (1 : Sq PairThreshold.H) Pencil.c ∧
    Reflect.across (PairThreshold.T d True) Pencil.c = swapM (Fin d) PairThreshold.H := by
  rw [PairThreshold.T,PairThreshold.on]
  exact ⟨rfl,(Reflect.values _ _).2.2⟩

theorem empty_word (z : Cube 1) : ThreeSAT.Witness [] (List.ofFn z) := by
  refine ⟨⟨[],rfl,by simp,rfl⟩,(ThreeSAT.Syntax.encode_mem_language_iff []).mpr ?_⟩
  simp [CNF.Is3CNF]

theorem counts :
    (Multiplicity.good (prefixTest [] [])).card=2 ∧
    (Multiplicity.good (prefixTest [] [true])).card=1 := by
  have e : Multiplicity.good (prefixTest [] [])=(Finset.univ : Finset (Cube 1)) := by
    ext z
    exact ⟨fun _ => Finset.mem_univ _,fun k =>
      Finset.mem_filter.mpr ⟨k,empty_word z,List.nil_prefix⟩⟩
  let all : Cube 1 := fun _ => true
  have h : Multiplicity.good (prefixTest [] [true])={all} := by
    ext z
    have word : List.ofFn z=[z 0] := by rw [List.ofFn_succ];rfl
    simp only [Multiplicity.good,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_singleton]
    change (ThreeSAT.Witness [] (List.ofFn z) ∧ [true] <+: List.ofFn z) ↔ z=all
    rw [and_iff_right (empty_word z),word]
    constructor
    · intro a
      have eq : z 0=true := by
        cases hz : z 0
        · rw [hz] at a; simp at a
        · rfl
      funext i
      have same : i=(0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      rw [same,eq]
    · rintro rfl;exact List.prefix_rfl
  rw [e,h,Finset.card_singleton]
  simp [Cube]

theorem distinct (t : ℕ) :
    score t [] []=score t [] [true] ∧
    (Reader.links t [] []).rank=(Reader.links t [] [true]).rank ∧
    (Reader.diagram t [] []).length=2*(Reader.diagram t [] [true]).length ∧
    0 < (Reader.diagram t [] [true]).length := by
  have l : PNP.PrefixLanguage.Live [] [] := (exists_prefix _ _).mp
    ⟨fun _ => true,empty_word _,List.nil_prefix⟩
  have r : PNP.PrefixLanguage.Live [] [true] := (exists_prefix _ _).mp
    ⟨fun _ => true,empty_word _,by rw [List.ofFn_succ];exact List.prefix_rfl⟩
  have p := Reader.positive_gain t 1
  rw [measured,measured,(Reader.numbers _ _ _).1,(Reader.numbers _ _ _).1,
    (Reader.numbers _ _ _).2,(Reader.numbers _ _ _).2,counts.1,counts.2]
  simp only [ite_eq_left l,ite_eq_left r,List.length_nil,zero_add]
  exact ⟨trivial,trivial,by ring,by positivity⟩

end
end KnotRoundTrip.Calibration
