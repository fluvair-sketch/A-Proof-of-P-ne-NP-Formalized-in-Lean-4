import FiberLocate

/-! The unsigned end-pair test, on the compiled family, is coNP-complete.
Even the all-zero address suffices for hardness. A verifier which
announces this defect is not automatically a polynomial-time test. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (SAT3 span side repeated payload)
open Stars (W)
open scoped Classical
noncomputable section

private theorem least (a : W) : List.replicate a.length false ≤ a := by
  induction a with
  | nil => exact le_rfl
  | cons b u ih =>
    rw [List.length_cons,List.replicate_succ]
    cases b
    · rcases lt_or_eq_of_le ih with lt|eq
      · exact (show false :: List.replicate u.length false < false :: u from
          List.Lex.cons lt).le
      · rw [eq]
    · exact (show false :: List.replicate u.length false < true :: u from
        List.Lex.rel (by decide)).le

theorem above_zero {x : W} (sat : x ∈ SAT3) :
    ∃ a, candidate x a ∧ flip (repeated x false) < a := by
  obtain ⟨w,ok⟩ := (SAT.ThreeSAT.mem_language_iff_witness x).mp sat
  have le := SAT.ThreeSAT.witness_length_le _ _ ok
  let u := pair w (List.replicate (span x-(2*w.length+3)) false)
  have size : u.length+1 = span x := by
    unfold u span;rw [pair_length,List.length_replicate];omega
  have mem : true ∈ u := by
    unfold u pair
    simp [delimit]
  have diff : List.replicate u.length false ≠ u := by
    intro e
    rw [← e] at mem
    simp at mem
  have a : candidate x (true :: u) := by
    refine ⟨size,Or.inr ⟨rfl,?_⟩⟩
    simpa only [verifies,payload,u,List.drop_succ_cons,List.drop_zero,pairFst_pair] using ok
  refine ⟨_,a,?_⟩
  rw [repeated,← size,List.replicate_succ,flip]
  exact List.Lex.cons (lt_of_le_of_ne (least u) diff)

theorem zero_iff {x y : W} (ok : Built x y) :
    gap y (repeated x false) ↔ x ∉ SAT3 := by
  rw [neither_needs_order ok,missing ok,missing ok]
  constructor
  · rintro (w|w) yes
    · have e := (answer w).1.mpr yes
      rw [Shores.repeated_side] at e;contradiction
    · obtain ⟨a,c,lt⟩ := above_zero yes
      exact not_lt_of_ge (w.2 a c) lt
  · exact fun no => Or.inl (zero_case no)

/-- The easy all-zero probe can be made from y alone. -/
theorem origin_iff {x y : W} (ok : Built x y) :
    gap y (Shores.zero y) ↔ x ∉ SAT3 := by
  have v : Stars.vertex y (repeated x false) :=
    (ok.2.1 _).mpr List.length_replicate
  have le := (Stars.address_length v).trans (fallback x).1
  rw [Shores.zero,le]
  exact zero_iff ok

theorem beaten (x a : W) :
    ¬best x a ↔ ∃ b, b.length ≤ span x ∧ reject x a b := by
  constructor
  · intro h
    by_cases ok : candidate x a
    · have bigger : ∃ b, candidate x b ∧ a < b := by
        by_contra! all
        exact h ⟨ok,all⟩
      obtain ⟨b,c,lt⟩ := bigger
      exact ⟨_,c.1.le,Or.inr ⟨c,(leading_iff a b (ok.1.trans c.1.symm)).mpr lt⟩⟩
    · exact ⟨[],Nat.zero_le _,Or.inl ok⟩
  · rintro ⟨b,_,bad|⟨valid,high⟩⟩ win
    · exact bad win.1
    · exact not_lt_of_ge (win.2 b valid)
        ((leading_iff a b (win.1.1.trans valid.1.symm)).mp high)

def gapLang (g : W → W) : Language :=
  {t | gap (g (pairFst t)) (pairSnd t)}

def check (z : W) :=
  let x := pairFst (pairFst z)
  let a := pairSnd (pairFst z)
  let b := pairFst (pairSnd z)
  let c := pairSnd (pairSnd z)
  (b.length ≤ span x ∧ reject x a b) ∧
  (c.length ≤ span x ∧ reject x (flip a) c)

theorem check_P : {z | check z} ∈ P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have b := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have c := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have cap := Shores.span_fp.comp x
  have verify {u v : W → W} (hu : u ∈ FP) (hv : v ∈ FP) :
      FPPred (fun z => (v z).length ≤ span (pairFst (pairFst z)) ∧
        reject (pairFst (pairFst z)) (u z) (v z)) :=
    (FPPred.le (UnaryFn.length hv) cap).and ((candidate_fp x hu).not.or
      ((candidate_fp x hv).and (leading_fp hu hv)))
  exact FPPred.mem_P ((verify a b).and (verify (mem_FP_comp a public_flip) c))

theorem upper {g : W → W} (ok : ∀ x, Built x (g x)) : gapLang g ∈ coNP := by
  let p := Polynomial.C 6 * Polynomial.X + Polynomial.C 20
  have eq : (gapLang g)ᶜ = polyExistsLang p {z | check z} := by
    ext t
    simp only [gapLang,Set.mem_compl_iff,Set.mem_ofPred_eq,mem_polyExistsLang,check,
      pairFst_pair,pairSnd_pair,neither_needs_order (ok _),missing (ok _),not_or,beaten]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      refine ⟨pair u v,?_,by rw [pairFst_pair,pairSnd_pair];exact ⟨hu,hv⟩⟩
      have h1 := hu.1
      have h2 := hv.1
      have len := pairFst_length_le t
      unfold span at h1 h2
      simp only [p,pair_length,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C]
      omega
    · rintro ⟨z,_,hu,hv⟩
      exact ⟨⟨_,hu⟩,⟨_,hv⟩⟩
  exact mem_complClass.mpr (eq.symm ▸ exists_bound p check_P)

theorem complete {g : W → W} (ok : ∀ x, Built x (g x)) : coNPComplete (gapLang g) := by
  refine ⟨upper ok,SAT.ThreeSAT.NPHard_language.compl.of_reduction
    ⟨_,mem_FP_pair id_mem_FP (Shores.repeated_fp false),fun x => ?_⟩⟩
  simpa only [gapLang,Set.mem_ofPred_eq,Set.mem_compl_iff,pairFst_pair,pairSnd_pair,id_eq]
    using (zero_iff (ok x)).symm

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.origin_iff
#print axioms BarrierRoundTrip.Thread.complete
