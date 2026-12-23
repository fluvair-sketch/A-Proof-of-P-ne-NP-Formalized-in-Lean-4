import PlainCharge

/-! Ordinary one-turn return as computations on the original words.
The downward map hands over only (y,w). The upward map reads the owner
of w. The input address is not appended as an extra field. A negative
answer uses the old diagonal prefix, not a fabricated solution. -/
namespace BarrierRoundTrip.Plain
open Complexity
open Stars (W vertex edge live owner)
open Shores (SAT3 repeated)
open Thread (Built)
open scoped Classical
noncomputable section

def back (z : W) := pair (pairFst z) (owner (pairFst z) (pairSnd z))
def down (f : W → W) (z : W) := pair (pairFst z) (f z)
def easy (z : W) := Pinned.easy ++ pairSnd z
def answer (y a w : W) := edge y a w ∨ (Shores.hole y a ∧ w=Pinned.easy++a)

theorem back_fp : back ∈ FP := mem_FP_pair pairFst_mem_FP Stars.owner_fp
theorem down_fp {f : W → W} (hf : f ∈ FP) : down f ∈ FP := mem_FP_pair pairFst_mem_FP hf
theorem easy_fp : easy ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP _) pairSnd_mem_FP
theorem read_easy {y a : W} (v : vertex y a) : owner y (Pinned.easy++a)=a := by
  rw [owner,Stars.address_length v,← Pinned.easy_length,List.drop_left,List.take_length]

theorem once {y a w : W} (p : answer y a w) :
    owner y w=a ∧ (edge y a w ↔ live y a) ∧ (Cut.tag w=true ↔ live y a) := by
  rcases p with e|⟨u,rfl⟩
  · have yes : live y a := ⟨w,e⟩
    have on : Cut.tag w=true := by
      obtain ⟨t,h⟩ := e.2.2
      rw [← h];rfl
    exact ⟨Stars.owned e,iff_of_true e yes,iff_of_true on yes⟩
  · exact ⟨read_easy u.1,iff_of_false (fun h => u.2 ⟨_,h⟩) u.2,
      iff_of_false Bool.false_ne_true u.2⟩

theorem one_loop {y a : W} (f : W → W) (yes : answer y a (f (pair y a))) :
    back (down f (pair y a))=pair y a := by
  simp only [back,down,pairFst_pair,pairSnd_pair,(once yes).1]

/-- Without requiring the second route when it exists, a literal
one-turn return is already uniform on all these inputs. -/
theorem bypass {y a : W} (b : Shores.linked y) (v : vertex y a) :
    (∀ i, firstRoute y a i (easy (pair y a))) ∧
    back (down easy (pair y a))=pair y a := by
  simp only [back,down,easy,pairFst_pair,pairSnd_pair,read_easy v]
  exact ⟨present b v,trivial⟩

theorem reply {y a w : W} (b : Shores.linked y) (p : answer y a w) :
    (∀ i, routed y a i i w) ∨
      (spare y a ∧ (∀ i, firstRoute y a i w)) := by
  rcases p with e|⟨u,rfl⟩
  · exact Or.inl (fun i => (literal b _ _ _ _).mpr ⟨rfl,e⟩)
  · exact Or.inr ⟨(spare_iff b _).mpr u,present b u.1⟩

/-- Correct negative answers have a separate semantic condition. The
easy prefix by itself is not a certificate of nonexistence. -/
theorem choose (eq : P = NP) :
    ∃ f ∈ FP, ∀ y a, vertex y a → answer y a (f (pair y a)) := by
  let V : Language := {t | edge (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have quick : V ∈ P :=
    FPPred.mem_P ((Stars.vertex_fp y a).and (Stars.extension_fp y a pairSnd_mem_FP))
  obtain ⟨f,fast,gives⟩ := ReturnSearch.selector eq (Polynomial.X+1) quick
  have ask : FPPred (fun z => z ∈ Stars.incident) :=
    exists_decisionFn_of_mem_P (eq.symm ▸ Stars.incident_np)
  refine ⟨_,ask.ite_mem_FP fast easy_fp,fun y a v => ?_⟩
  by_cases yes : live y a
  · rw [ite_eq_left ((Stars.at_pair _ _).mpr yes)]
    obtain ⟨w,h⟩ := yes
    have cap : w.length ≤ (pairFst y).length + 1 :=
      SAT.ThreeSAT.witness_length_le _ _ h.2.1
    have le := pairFst_length_le y
    have pos : pair y a ∈ polyExistsLang (Polynomial.X+1) V :=
      ⟨w,by rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,pair_length];omega,
        by simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using h⟩
    left
    have e : pair (pair y a) (f (pair y a)) ∈ V := (gives _ pos).2
    simpa only [V,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] using e
  · rw [ite_eq_right (mt (Stars.at_pair _ _).mp yes),easy,pairSnd_pair]
    exact Or.inr ⟨⟨v,yes⟩,rfl⟩

def Honest (g : W → W) :=
  ∃ f ∈ FP, ∀ x a, vertex (g x) a →
    answer (g x) a (f (pair (g x) a)) ∧ back (down f (pair (g x) a))=pair (g x) a

theorem zero_live {x y : W} (b : Built x y) :
    live y (repeated x false) ↔ x ∈ SAT3 := by
  have v := (b.2.1 (repeated x false)).mpr List.length_replicate
  have no : Shores.hole y (repeated x false) ↔ x ∉ SAT3 := by
    rw [Thread.missing b]
    exact ⟨fun win sat => Bool.false_ne_true
      ((Shores.repeated_side x false).symm.trans ((Thread.answer win).1.mpr sat)),
      Thread.zero_case⟩
  rw [Shores.hole,and_iff_right v] at no
  exact not_iff_not.mp no

theorem honest_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Honest g ↔ P = NP := by
  constructor
  · rintro ⟨f,hf,all⟩
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    have test := Cut.tag_public.comp (mem_FP_comp (mem_FP_pair fp (Shores.repeated_fp false)) hf)
    apply test.of_iff
    intro x
    have v := ((ok x).2.1 (repeated x false)).mpr List.length_replicate
    exact (once (all _ _ v).1).2.2.trans (zero_live (ok x))
  · intro eq
    obtain ⟨f,hf,all⟩ := choose eq
    exact ⟨f,hf,fun x a v => ⟨all _ _ v,one_loop f (all _ _ v)⟩⟩

theorem only_one_no {x y h : W} (b : Built x y) (u : Shores.hole y h) (f : W → W)
    (all : ∀ a, vertex y a → answer y a (f (pair y a))) (a : W) (v : vertex y a) :
    back (down f (pair y a))=pair y a ∧
      (Cut.tag (f (pair y a)) = false ↔ a=h) := by
  have p := all a v
  refine ⟨one_loop f p,?_⟩
  rw [← Thread.singleton b u,Shores.hole,and_iff_right v,← (once p).2.2]
  cases Cut.tag (f (pair y a)) <;> decide

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.bypass
#print axioms BarrierRoundTrip.Plain.once
#print axioms BarrierRoundTrip.Plain.choose
#print axioms BarrierRoundTrip.Plain.honest_iff
#print axioms BarrierRoundTrip.Plain.only_one_no
