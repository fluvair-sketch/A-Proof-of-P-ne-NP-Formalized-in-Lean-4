import TwinTruth
import CenterClass

/-! A fixed NP-complete source of actual exact-3 boards. The first
map genuinely shortens the board and discards a branch bit. A middle
certificate is checked using only m. No identifier of a former board
survives in either of the two reverse maps. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Hub (erase erase_fp)
open scoped Classical
noncomputable section

def shape (x : W) := x=text (erase x) false ∨ x=text (erase x) true
def impossible := CNF.encode [[]]
def press (x : W) := if shape x then erase x else impossible
def source : Language := {x | shape x ∧ x∈ThreeSAT.language}
def paths : Language :=
  {z | pairSnd z=text (pairFst z) false ∨ pairSnd z=text (pairFst z) true}

theorem no : impossible∉SAT.language := by
  rintro ⟨φ,e,w,h⟩
  have q : ([[]]:CNF)=φ := CNF.encode_injective e
  subst φ;exact Bool.false_ne_true h

theorem shape_fp : FPPred shape := by
  have test (i) := Board.eq_fp id_mem_FP (mem_FP_comp erase_fp (quick i))
  exact (test false).or (test true)
theorem press_fp : press∈FP := shape_fp.ite_mem_FP erase_fp (constFn_mem_FP impossible)
theorem typed_source {x : W} (h : shape x) : x∈ThreeSAT.Syntax.language :=
  h.elim (fun e => e.symm ▸ typed _ _) (fun e => e.symm ▸ typed _ _)

theorem fits (m : W) (s : Bool) : shape (text m s) := by
  rw [shape,recovers];cases s <;> simp

theorem returns (m : W) (s : Bool) : press (text m s)=m := by
  rw [press,ite_eq_left (fits _ _),recovers]

theorem reduction (x : W) : x∈source ↔ press x∈SAT.language := by
  by_cases t : shape x
  · rw [source,Set.mem_ofPred_eq,and_iff_right t,press,ite_eq_left t]
    rcases t with l|r
    · exact (iff_of_eq (congrArg (·∈ThreeSAT.language) l)).trans (same_answer _ _)
    exact (iff_of_eq (congrArg (·∈ThreeSAT.language) r)).trans (same_answer _ _)
  simp [source,press,t,no]

theorem complete : NPComplete source := by
  have id : source=press ⁻¹' SAT.language := Set.ext reduction
  refine ⟨by rw [id];exact mem_NP_preimage press_fp SAT.language_mem_NP,
    SAT.NPHard_language.of_reduction ⟨_,quick false,fun z => ?_⟩⟩
  rw [reduction,returns]

theorem compresses {x : W} (domain : shape x) :
    (press x).length<x.length ∧ ∃ s, x=text (press x) s := by
  rw [press,ite_eq_left domain]
  have e : ∃ s, x=text (erase x) s :=
    domain.elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)
  obtain ⟨s,h⟩ := e
  exact ⟨(shorter (erase x) s).trans_eq (congrArg List.length h.symm),s,h⟩

theorem no_inverse (m : W) :
    press (text m false)=press (text m true) ∧ text m false≠text m true ∧
    ∀ f : W → W, ¬ (∀ s, f (press (text m s))=text m s) := by
  have same := (returns m false).trans (returns m true).symm
  exact ⟨same,different m,fun f ok => different m
    ((ok false).symm.trans ((congrArg f same).trans (ok true)))⟩

/-- The verifier and this declaration have no old input argument. -/
def checks (m w : W) := SAT.Witness m w
theorem independent :
    pairLang checks∈P ∧ (∀ m, (∃ w, checks m w) ↔ m∈SAT.language) ∧
    ∀ x, (∃ w, checks (press x) w) ↔ x∈source :=
  ⟨SAT.pairLang_witness_mem_P,fun m => (SAT.mem_language_iff_witness m).symm,
    fun x => (SAT.mem_language_iff_witness _).symm.trans (reduction x).symm⟩

theorem question :
    (P=NP ↔ SAT.language∈P) ∧ (P=NP ↔ source∈P) :=
  ⟨⟨fun eq => eq.symm ▸ SAT.language_mem_NP,SAT.NPHard_language.P_eq_NP_of_mem_P⟩,
    ⟨fun eq => eq.symm ▸ complete.1,complete.2.P_eq_NP_of_mem_P⟩⟩

theorem path_fp : paths∈P := by
  have ok (i) := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (quick i))
  exact FPPred.mem_P ((ok false).or (ok true))

theorem arm (m : W) (i : Bool) : Center.legal paths m (text m i) := by
  cases i <;> simp [Center.legal,paths]
theorem alternatives {m x : W} :
    Center.legal paths m x ↔ x=text m false ∨ x=text m true := by
  simp [Center.legal,paths]
end
end KnotRoundTrip.Next.Twin
