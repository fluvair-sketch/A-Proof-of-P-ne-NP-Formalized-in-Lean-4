import ClockMeaning

/-! Put the P diagonal *inside* a fixed NP relation. Its canonical
inclusion uses b=a. The only other admissible moves advance strictly.
No timing parity, arbitrary program quantification or negative oracle
is needed to identify the exceptional address. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Thread (candidate best leading marked Built)
open Shores (SAT3 repeated span)
open Stars (W live)
open scoped Classical
noncomputable section

def diagonal (x a b : W) := candidate x a ∧ b=a
def advance (x a b : W) := candidate x a ∧ candidate x b ∧ a<b
def admits (x a b : W) := candidate x a ∧ candidate x b ∧ a≤b

def initial (x a : W) := ∃ b, admits x a b
def further (x a : W) := ∃ b, advance x a b
def single (x a : W) := initial x a ∧ ¬further x a
def direct : Language := {z | candidate (pairFst z) (pairSnd z)}
def later : Language := {z | further (pairFst z) (pairSnd z)}

theorem split (x a b : W) : admits x a b ↔ diagonal x a b ∨ advance x a b := by
  constructor
  · rintro ⟨p,q,le⟩
    rcases le.eq_or_lt with e|l
    · exact Or.inl ⟨p,e.symm⟩
    · exact Or.inr ⟨p,q,l⟩
  · rintro (⟨p,rfl⟩|⟨p,q,l⟩)
    · exact ⟨p,p,le_rfl⟩
    · exact ⟨p,q,l.le⟩

theorem inclusion (x a : W) :
    (candidate x a ↔ ∃! b, diagonal x a b) ∧
    (initial x a ↔ candidate x a) ∧
    (further x a → initial x a) := by
  have e : initial x a ↔ candidate x a :=
    ⟨fun ⟨_,p,_,_⟩ => p,fun p => ⟨a,p,p,le_rfl⟩⟩
  exact ⟨⟨fun p => ⟨a,⟨p,rfl⟩,fun _ h => h.2⟩,fun ⟨_,p,_⟩ => p.1⟩,e,
    fun ⟨_,p,_,_⟩ => e.mpr p⟩

theorem boundary (x a : W) : single x a ↔ best x a := by
  rw [single,(inclusion x a).2.1]
  constructor
  · rintro ⟨p,no⟩
    exact ⟨p,fun b q => le_of_not_gt (fun l => no ⟨b,p,q,l⟩)⟩
  · rintro ⟨p,max⟩
    exact ⟨p,fun ⟨b,_,q,l⟩ => not_lt_of_ge (max b q) l⟩

theorem unique (x : W) : ∃! a, single x a := by
  simp_rw [boundary]
  exact Thread.max_unique x

theorem remaining {x y : W} (ok : Built x y) (a : W) :
    (further x a ↔ candidate x a ∧ live y a) ∧
    (single x a ↔ Plain.spare y a) ∧
    (single x a ↔ Shores.hole y a) := by
  have eq : single x a ↔ Shores.hole y a := (boundary x a).trans (Thread.missing ok a).symm
  refine ⟨?_,eq.trans (Plain.spare_iff ok.1 a).symm,eq⟩
  constructor
  · intro go
    have ca := (inclusion _ _).2.1.mp ((inclusion _ _).2.2 go)
    have v := (ok.2.1 _).mpr ca.1
    exact ⟨ca,Classical.byContradiction fun no => (eq.mpr ⟨v,no⟩).2 go⟩
  · rintro ⟨ca,l⟩
    exact Classical.byContradiction fun no =>
      (eq.mp ⟨(inclusion _ _).2.1.mpr ca,no⟩).2 l

theorem concrete {x y : W} (ok : Built x y) (a : W) :
    ((decide (initial x a) ^^ decide (further x a))=marked y a) ∧
    (single x a → (∃! b, admits x a b) ∧
      (∀ i, Plain.firstRoute y a i (Pinned.easy++a)) ∧ ∀ i j w, ¬ Plain.routed y a i j w) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [marked,decide_eq_true_iff,← (remaining ok a).2.2,single]
    have sub := (inclusion x a).2.2
    by_cases g : further x a
    · simp [g,sub g]
    · simp [g]
  · intro u
    have max := (boundary _ _).mp u
    refine ⟨⟨a,⟨max.1,max.1,le_rfl⟩,?_⟩,(remaining ok a).2.1.mp u⟩
    exact fun b h => le_antisymm (max.2 b h.2.1) h.2.2

/-- Two fixed predicates on identical problem inputs. The inclusion
of complexity classes goes the other way from the inclusion of these
two sets of accepting query words. -/
theorem easy : direct ∈ P :=
  FPPred.mem_P (Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP)
theorem p_into_np : direct ∈ NP := P_subset_NP easy

theorem hard_upper : later ∈ NP := by
  let V : Language := {z | advance (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have verify : V ∈ P := by
    apply FPPred.mem_P
    apply ((Thread.candidate_fp x a).and ((Thread.candidate_fp x pairSnd_mem_FP).and
      (Thread.leading_fp a pairSnd_mem_FP))).of_iff
    intro z
    apply and_congr_right
    intro ca
    apply and_congr_right
    intro cb
    exact Thread.leading_iff _ _ (ca.1.trans cb.1.symm)
  have e : later = polyExistsLang Thread.radius V := by
    ext z
    simp only [later,further,Set.mem_ofPred_eq,mem_polyExistsLang,V,pairFst_pair,pairSnd_pair]
    refine ⟨fun ⟨a,q⟩ => ⟨a,?_,q⟩,fun ⟨a,_,q⟩ => ⟨a,q⟩⟩
    have le := pairFst_length_le z
    rw [q.2.1.1,span,Thread.radius,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_C]
    omega
  rw [e];exact exists_bound _ verify

theorem zero (x : W) :
    initial x (repeated x false) ∧ (further x (repeated x false) ↔ x ∈ SAT3) := by
  have directAt := (inclusion x _).2.1.mpr (Thread.fallback x)
  refine ⟨directAt,?_⟩
  constructor
  · intro next
    exact Classical.byContradiction fun no =>
      ((boundary _ _).mpr (Thread.zero_case no)).2 next
  · intro sat
    by_contra no
    have max := (boundary _ _).mp ⟨directAt,no⟩
    exact Bool.false_ne_true ((Shores.repeated_side x false).symm.trans
      ((Thread.answer max).1.mpr sat))

theorem complete : NPComplete later := by
  refine ⟨hard_upper,SAT.ThreeSAT.NPHard_language.of_reduction
    ⟨_,mem_FP_pair id_mem_FP (Shores.repeated_fp false),fun x => ?_⟩⟩
  simpa only [later,Set.mem_ofPred_eq,id_eq,pairFst_pair,pairSnd_pair] using (zero x).2.symm

theorem proper : later ⊂ direct := by
  constructor
  · intro z h
    exact (inclusion _ _).2.1.mp ((inclusion _ _).2.2 h)
  · intro sub
    obtain ⟨a,u,_⟩ := unique []
    have mem : pair [] a ∈ direct := by
      simp only [direct,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
      exact (inclusion _ _).2.1.mp u.1
    have accepted := sub mem
    simp only [later,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair] at accepted
    exact u.2 accepted

theorem fixed_language : later ∈ P ↔ P = NP :=
  ⟨fun h => complete.2.P_eq_NP_of_mem_P h,fun e => e.symm ▸ hard_upper⟩

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.inclusion
#print axioms BarrierRoundTrip.Boundary.remaining
#print axioms BarrierRoundTrip.Boundary.concrete
#print axioms BarrierRoundTrip.Boundary.p_into_np
#print axioms BarrierRoundTrip.Boundary.complete
#print axioms BarrierRoundTrip.Boundary.proper
#print axioms BarrierRoundTrip.Boundary.fixed_language
