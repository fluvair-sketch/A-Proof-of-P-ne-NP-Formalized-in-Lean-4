import TwinFinal
import Complexitylib.Classes.NP.CoNP

/-! No address is required as part of the middle INPUT. The same
central program can output both full names. Verification of a plain
candidate and certification of the maximum are distinguished. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best)
open scoped Classical
noncomputable section

def packet (m a : W) := pair a (pair (send m false a) (send m true a))
def accepts (m w : W) := candidate (centre m) (pairFst w) ∧ w=packet m (pairFst w)
def completeAt (m w : W) := best (centre m) (pairFst w) ∧ w=packet m (pairFst w)
def certify : Language := {z | completeAt (pairFst z) (pairSnd z)}

theorem packet_fp {m a : W → W} (x : m∈FP) (y : a∈FP) :
    (fun z => packet (m z) (a z))∈FP := by
  have t := mem_FP_pair y (mem_FP_pair (send_poly x y false) (send_poly x y true))
  exact t
theorem checkable : pairLang accepts∈P := by
  let u := fun z : W => pairFst z
  let v := fun z : W => pairSnd z
  have a := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have b := Thread.candidate_fp (mem_FP_comp pairFst_mem_FP centre_fp) a
  have c := Board.eq_fp pairSnd_mem_FP (packet_fp pairFst_mem_FP a)
  have d := Board.eq_fp id_mem_FP (mem_FP_pair pairFst_mem_FP pairSnd_mem_FP)
  apply FPPred.mem_P
  refine (d.and (b.and c)).of_iff fun z => ?_
  constructor
  · rintro ⟨e,h⟩;exact ⟨_,_,e,h⟩
  rintro ⟨m,w,rfl,h⟩
  simp only [id_eq,pairFst_pair,pairSnd_pair,Function.comp_apply,true_and]
  exact h

theorem on_ticket (m a : W) : completeAt m (packet m a) ↔ best (centre m) a := by
  simp only [completeAt,packet,pairFst_pair,and_true]

theorem sounds {m w : W} (v : completeAt m w) :
    accepts m w ∧
    best (text m false) (pairFst (pairSnd w)) ∧ best (text m true) (pairSnd (pairSnd w)) ∧
    (Shores.side (pairFst w)=true ↔ m∈SAT.language) := by
  have same := congrArg pairSnd v.2
  rw [packet,pairSnd_pair] at same
  refine ⟨⟨v.1.1,v.2⟩,?_,?_,(Thread.answer v.1).1.trans (middle_sat _)⟩
  · rw [same,pairFst_pair];exact reaches v.1 _
  rw [same,pairSnd_pair];exact reaches v.1 _

theorem full (m : W) : ∃! w, completeAt m w := by
  obtain ⟨a,q,unique⟩ := Thread.max_unique (centre m)
  exact ⟨_,(on_ticket m a).mpr q,fun w h => h.2.trans (congrArg (packet m) (unique _ h.1))⟩

def program := ∃ f∈FP, ∀ m, completeAt m (f m)

theorem one_input : program ↔ P=NP := by
  constructor
  · rintro ⟨f,p,hit⟩
    apply SAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    exact (Shores.side_fp (mem_FP_comp p pairFst_mem_FP)).of_iff
      fun m => (sounds (hit m)).2.2.2
  intro eq
  obtain ⟨f,p,h⟩ := BarrierRoundTrip.Boundary.selector_iff.mpr eq
  have w := mem_FP_comp centre_fp p
  exact ⟨_,packet_fp id_mem_FP w,fun m => (on_ticket _ _).mpr
    ((BarrierRoundTrip.Boundary.one_word _ _).mp (h _))⟩

theorem cert_upper : certify∈coNP := by
  let fail := pair ThreeSAT.fallbackEncoding []
  have bad : fail∉BarrierRoundTrip.Boundary.peak := by
    intro e
    have h : best ThreeSAT.fallbackEncoding [] := by
      simpa only [fail,BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using e
    have q := h.1.1;simp [Shores.span] at q
  let A := fun z => pairFst (pairSnd z)
  let Q := fun z => pairSnd z=packet (pairFst z) (A z)
  let f := fun z => if Q z then pair (centre (pairFst z)) (A z) else fail
  have a := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have u : FPPred Q := Board.eq_fp pairSnd_mem_FP (packet_fp pairFst_mem_FP a)
  have p : f∈FP := u.ite_mem_FP (mem_FP_pair (mem_FP_comp pairFst_mem_FP centre_fp) a)
    (constFn_mem_FP fail)
  have e : certify=f ⁻¹' BarrierRoundTrip.Boundary.peak := by
    ext z
    change best (centre (pairFst z)) (A z) ∧ Q z ↔ f z∈BarrierRoundTrip.Boundary.peak
    unfold f
    by_cases q : Q z
    · rw [ite_eq_left q,and_iff_left q]
      simp only [BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
    rw [ite_eq_right q]
    exact iff_of_false (fun h => q h.2) bad
  rw [e]
  exact mem_complClass.mpr (mem_NP_preimage p (mem_complClass.mp BarrierRoundTrip.Boundary.co_complete.1))

theorem cert_complete : coNPComplete certify := by
  have hard : coNPHard (SAT.languageᶜ) := SAT.NPHard_language.compl
  let f := fun z => pair (Guard.word z) (packet (Guard.word z) (Guard.start (Guard.word z)))
  have p : f∈FP := by
    have w := Guard.word_fp
    have a := mem_FP_pair w (packet_fp w (mem_FP_comp w Guard.start_fp))
    exact a
  refine ⟨cert_upper,hard.of_reduction ⟨f,p,fun z => ?_⟩⟩
  have same : centre (Guard.word z)=Guard.word z := by
    obtain ⟨_,e,h,_⟩ := from_empty (Guard.empty z)
    exact (direct e h).trans e.symm
  simp only [f,certify,Set.mem_ofPred_eq,Set.mem_compl_iff,pairFst_pair,pairSnd_pair,
    on_ticket,same,Guard.top]
end
end KnotRoundTrip.Next.Twin
