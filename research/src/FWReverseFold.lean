import FWReversePublic

/-! Exact semantic substitute for the requested positive implication.
    A target one forces a change of selected record at a live parent.
    The two records are legal, unequal and on the same compiled board. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

open SolverImage (pick mask)
def parent (u : Addr m) := mask (data u)

theorem parent_len (u : Addr m) : (parent u).length=4+m := SolverImage.mask_length _

theorem survives_iff (rev : Return C X) (u : Addr m) {w : Bits}
    (h : Back X w (reserve u)) :
    (label C).target u=1 ↔ w∉SolverImage.image X (4+m) := by
  have test := SolverImage.survives (p:=parent u) h
  rw [parent_len] at test
  exact (rev.1 u).2.symm.trans (not_not.symm.trans (not_congr test).symm)

theorem keep_iff (rev : Return C X) (f : Bool → Bool → Bool) :
    Transfer C f ↔
      ∀ i, f false (rightBit i)=false → ∀ w,
        Back X w (reserve (liveRow C.alpha i)) → w∈SolverImage.image X (4+m) := by
  constructor
  · intro send i yes w ok
    exact Classical.byContradiction fun miss => Bool.false_ne_true
      (yes.symm.trans (send i ((survives_iff rev _ ok).mpr miss)))
  intro keep i bit
  obtain ⟨w,h,_,_⟩ := rev.2 (liveRow C.alpha i)
  exact Bool.eq_true_of_not_eq_false fun no =>
    (survives_iff rev _ h).mp bit (keep i no w h)

theorem change (rev : Return C X) (u : Addr m)
    (bit : (label C).target u=1) :
    ∃ w v, Back X w (reserve u) ∧ Back X v (ask u) ∧ Back X v (parent u) ∧
      Complexity.SAT.ThreeSAT.Witness X w ∧ Complexity.SAT.ThreeSAT.Witness X v ∧
      parent u <+: w ∧ parent u <+: v ∧
      w∈SolverImage.image X (4+m+1) ∧ w∉SolverImage.image X (4+m) ∧
      v∈SolverImage.image X (4+m) ∧ w≠v ∧
      ∀ rd : Reader, Correct rd →
        pick rd X (reserve u)=w ∧ pick rd X (parent u)=v ∧
        pick rd X (ask u)=v ∧ SelfRecognition.reply rd X u=1 := by
  obtain ⟨w,bw,right,eq⟩ := rev.2 u
  obtain ⟨v,bv⟩ := SolverImage.has_back ((rev.1 u).2.mpr bit)
  have folded : Back X v (parent u) := .zero bv
  have stays : v∈SolverImage.image X (4+m) := ⟨parent u,parent_len _,folded⟩
  have gone := eq.mp bit
  exact ⟨w,v,bw,bv,folded,bw.full.1,bv.full.1,
    (List.prefix_append _ [true]).trans bw.prefix_of,folded.prefix_of,
    right,gone,stays,fun e => gone (e.symm ▸ stays),
    fun rd ok => ⟨((SolverImage.back_iff ok _ _ _).mp bw).2,
      ((SolverImage.back_iff ok _ _ _).mp folded).2,((SolverImage.back_iff ok _ _ _).mp bv).2,
      (congrFun (SelfRecognition.exact_reply ok rev.1) u).trans bit⟩⟩

theorem switch_iff (rev : Return C X) (rd : Reader) (ok : Correct rd) (u : Addr m) :
    (label C).target u=1 ↔ pick rd X (parent u)≠pick rd X (reserve u) := by
  constructor
  · intro yes
    obtain ⟨w,v,_,_,_,_,_,_,_,_,_,_,ne,run⟩ := change rev u yes
    obtain ⟨right,first,_⟩ := run rd ok
    rw [right,first]
    exact ne.symm
  intro diff
  obtain ⟨w,bw,_,_⟩ := rev.2 u
  by_contra off
  have rolled : Back X w (parent u) := .one bw (mt (rev.1 u).2.mp off)
  exact diff ((((SolverImage.back_iff ok _ _ _).mp rolled).2).trans
    ((SolverImage.back_iff ok _ _ _).mp bw).2.symm)

theorem same_pick_iff (rev : Return C X) (rd : Reader) (ok : Correct rd)
    (f : Bool → Bool → Bool) :
    Transfer C f ↔ ∀ i, f false (rightBit i)=false →
      let u := liveRow C.alpha i
      pick rd X (parent u)=pick rd X (reserve u) := by
  constructor
  · intro tr i clear u
    exact Classical.byContradiction fun diff => Bool.false_ne_true
      (clear.symm.trans (tr i ((switch_iff rev rd ok u).mpr diff)))
  intro same i bit
  exact Bool.eq_true_of_not_eq_false fun keep =>
    (switch_iff rev rd ok _).mp bit (same i keep)

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.survives_iff
#print axioms FinalWeave.Reverse.keep_iff
#print axioms FinalWeave.Reverse.change
#print axioms FinalWeave.Reverse.switch_iff
#print axioms FinalWeave.Reverse.same_pick_iff
