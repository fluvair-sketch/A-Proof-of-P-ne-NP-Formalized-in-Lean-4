import Reading
import Archive

/-! # Only the joint rematching problem incurs a search obligation -/
namespace ReadCost
open Complexity PNP LivePairs LiveFork OnePoint FixedTests Reading
open PNP.PrefixLanguage (Word)
open Filter Topology
open scoped Classical
noncomputable section

private theorem same_word {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    FPPred fun z => a z = b z := by
  have hlen : ∀ z, (Cobham.eqFlag (a z) (b z)).length ≤ 1 := by
    intro z
    rcases Cobham.eqFlag_flag (a z) (b z) with h|h <;> simp [h]
  exact (FPPred.of_bounded_key (eqFlagFn_mem_FP ha hb) hlen (fun s => s = [true])).of_iff
    fun z => Cobham.eqFlag_eq_true_iff _ _

def ticket (e : Bool) (z : Word) :=
  valid (pairFst (pairFst z),pairSnd (pairFst z)) (e,pairSnd z)

theorem easy (e : Bool) : FPPred (ticket e) := by
  cases e with
  | false =>
    have p := same_word (constFn_mem_FP [true]) (constFn_mem_FP [false])
    exact p.of_iff fun z => by simp [ticket,valid]
  | true =>
    have hx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
    have hp := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
    have ok : FPPred (fun z => z ∈ pairLang SAT.ThreeSAT.Witness) :=
      exists_decisionFn_of_mem_P SAT.ThreeSAT.pairLang_witness_mem_P
    have isW := ok.comp (mem_FP_pair hx pairSnd_mem_FP)
    have pre := same_word hp (take_mem_FP pairSnd_mem_FP (UnaryFn.length hp))
    refine (isW.and pre).of_iff ?_
    intro z
    simp only [mem_pairLang_pair, Function.comp_apply, ticket,valid,Follow.Ext,true_and,
      List.prefix_iff_eq_take]

/-- For each of the finitely many public side, seed and enable flags, the
same physical computation keeps both record bits and the original input.
Unary words `[a,b]` represent a two-bit transcript. -/
theorem record_fp (d t e : Bool) : ∃ f ∈ FP, ∀ q w,
    f (pair (packed q) w) = [t, (record q d t (e,w)).2] := by
  let yesWord := [t,(t ^^ d) ^^ true]
  let noWord := [t,(t ^^ d) ^^ false]
  have h := (easy e).ite_mem_FP (constFn_mem_FP yesWord) (constFn_mem_FP noWord)
  refine ⟨_,h,?_⟩
  intro q w
  simp only [ticket,packed,pairFst_pair,pairSnd_pair,record,check]
  by_cases ok : valid q (e,w)
  · simp [ok,yesWord]
  · simp [ok,noWord]

/-- The record and a pre-existing replay function can be run and archived
jointly. The transcript does not cause deletion of a public program. -/
theorem archive (d t e : Bool) (g : Word → Word) (hg : g ∈ FP) :
    ∃ z ∈ FP, ∀ q w, let a := pair (packed q) w
      pairFst (z a) = a ∧ pairFst (pairSnd (z a)) = [t,(record q d t (e,w)).2] ∧
      pairSnd (pairSnd (z a)) = g a := by
  obtain ⟨f,hf,eq⟩ := record_fp d t e
  obtain ⟨fp,same⟩ := Archive.copy hf hg
  exact ⟨_,fp,fun q w => ⟨(same _).1,(same _).2.1.trans (eq q w),(same _).2.2⟩⟩

/-- One and the same positive-side accumulation point witnesses local
failure of every fixed efficient pair of candidates, even allowing all
choices of the two seeds and enable flags. This remains an equivalence. -/
def loses (q : Query) (f g : Word → Word) :=
  ∀ t s e d, record q false t (e,f (packed q)) ≠ record q true s (d,g (packed q))

theorem rejects (q : Query) {f g : Word → Word}
    (l : ¬ Follow.Ext q (f (packed q))) (r : ¬ Follow.Ext q (g (packed q))) : loses q f g := by
  intro t s e d h
  have hit := extract h
  unfold recover at hit
  split at hit
  · exact l hit
  · exact r hit

theorem one_gap : ArithmeticTransfer.SourceTransfer ↔
    ∃ z, z ∈ side OnePoint.pos ∧ ∀ f ∈ FP, ∀ g ∈ FP, ∃ k,
      ∀ q, profile q k = z k → loses q f g := by
  constructor
  · intro src
    obtain ⟨z,hz⟩ := OnePoint.one_point.mp src
    refine ⟨z,hz.1,fun f hf g hg => ?_⟩
    obtain ⟨k,lf,rg⟩ := ((HardAnswers.rejects_eventually f hf).and
      (HardAnswers.rejects_eventually g hg)).exists
    exact ⟨k,fun q e => rejects q (lf z (Or.inl hz) _ e) (rg z (Or.inl hz) _ e)⟩
  · rintro ⟨z,s,none⟩
    apply criterion.mpr
    rintro ⟨f,g,hf,hg,win⟩
    obtain ⟨k,bad⟩ := none f hf g hg
    obtain ⟨q,hq,eq⟩ := LimitPoint.recover entry OnePoint.pos s k
    obtain ⟨t,u,e,d,h⟩ := win q hq
    exact bad q eq t u e d h
end
end ReadCost
