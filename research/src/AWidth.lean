import ACert

/-! Verifier definitions of UP and FewP. A path is indexed once by a
certificate string, including its length. Bounds supplied in unary can
depend on x. The polynomial length theorem converts them to fixed
polynomial bounds. No polynomial-time enumeration is built in. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Public Built)
open Plain (sound)
open Register (Gate)
open Stars (W)
open Guard (word)
open TwistWord (surplus)
open scoped Classical
noncomputable section

structure Verifies (L : Language) (S : W → Finset W) : Prop where
  publicTest : FPPred (fun z => pairSnd z∈S (pairFst z))
  width : ∃ w : W → ℕ, UnaryFn w ∧ ∀ z, ∀ a∈S z, a.length≤w z
  spec : ∀ z, (S z).Nonempty ↔ z∈L

def bounded (S : W → Finset W) := ∃ u : W → ℕ, UnaryFn u ∧ ∀ z, (S z).card ≤ u z
def UP : Set Language := {L | ∃ S, Verifies L S ∧ ∀ z, (S z).card≤1}
def FewP : Set Language := {L | ∃ S, Verifies L S ∧ bounded S}

variable {g : W → W} {d : Gate} {L K : Language} {S : W → Finset W}

theorem length_poly {u : W → ℕ} (w : UnaryFn u) :
    ∃ p : Polynomial ℕ, ∀ z, u z≤p.eval z.length := by
  obtain ⟨p,b⟩ := Cobham.output_length_poly_of_mem_FP w.mem_FP
  exact ⟨p,fun z => by simpa only [List.length_replicate] using b z⟩

theorem census : bounded S ↔ ∃ p : Polynomial ℕ, ∀ z, (S z).card ≤ p.eval z.length := by
  constructor
  · rintro ⟨u,f,t⟩
    obtain ⟨p,l⟩ := length_poly f
    exact ⟨p,fun z => (t z).trans (l z)⟩
  rintro ⟨p,b⟩
  have m : UnaryFn (fun z : W => p.eval z.length) :=
    (UnaryFn.length (polyRulerFn_mem_FP p id_mem_FP)).of_eq (fun _ => polyRuler_length _ _)
  exact ⟨_,m,b⟩

theorem Verifies.np (v : Verifies L S) : L∈NP := by
  obtain ⟨u,f,t⟩ := v.width
  obtain ⟨p,l⟩ := length_poly f
  let V : Language := {z | pairSnd z∈S (pairFst z)}
  have e : L=polyExistsLang p V := by
    ext z
    rw [← v.spec,mem_polyExistsLang]
    simp only [V,Set.mem_setOf_eq,pairFst_pair,pairSnd_pair]
    exact ⟨fun ⟨a,m⟩ => ⟨a,(t z a m).trans (l z),m⟩,fun ⟨a,_,m⟩ => ⟨a,m⟩⟩
  rw [e]
  exact exists_bound p (FPPred.mem_P v.publicTest)

theorem Verifies.pull (v : Verifies L S) {f : W → W} (t : f∈FP)
    (r : ∀ z, z∈K ↔ f z∈L) : Verifies K (fun z => S (f z)) := by
  obtain ⟨u,p,m⟩ := v.width
  have act := mem_FP_pair (mem_FP_comp pairFst_mem_FP t) pairSnd_mem_FP
  exact ⟨(v.publicTest.comp act).of_iff (fun _ => by simp),⟨_,p.comp t,fun z => m _⟩,
    fun z => (v.spec _).trans (r z).symm⟩

theorem included : UP ⊆ FewP ∧ FewP ⊆ NP := by
  constructor
  · rintro T ⟨S,v,b⟩
    exact ⟨S,v,_,UnaryFn.const 1,b⟩
  rintro T ⟨S,v,_⟩;exact v.np

theorem inherits (h : NPHard L) :
    (L∈UP → UP=NP) ∧ (L∈FewP → FewP=NP) := by
  constructor
  · rintro ⟨S,v,e⟩
    apply Set.Subset.antisymm (included.1.trans included.2)
    intro K n
    obtain ⟨f,t,r⟩ := h _ n
    exact ⟨_,v.pull t r,fun z => e _⟩
  rintro ⟨S,v,u,k,e⟩
  apply Set.Subset.antisymm included.2
  intro K n
  obtain ⟨f,t,r⟩ := h _ n
  exact ⟨_,v.pull t r,_,k.comp t,fun z => e _⟩

theorem construct (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) :
    Verifies SAT.language (records d) :=
  ⟨quick_records p,⟨_,Shores.span_fp.comp Guard.word_fp,sizes d⟩,decision b s⟩

/-- A bound is needed only on YES sources where the known start was refused.
There is no assertion that one can find the extra address deterministically. -/
theorem squeeze (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) :
    ((∀ z∈SAT.language, misses d z → excess d z≤1) → UP=NP) ∧
    (∀ u, UnaryFn u → (∀ z∈SAT.language, misses d z → excess d z≤u z) → FewP=NP) := by
  have v := construct b p s
  have off (z : W) (n : z∉SAT.language) : (records d z).card=0 :=
    Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mt (v.spec z).mp n))
  constructor
  · intro small
    apply (inherits SAT.NPHard_language).1
    refine ⟨_,v,fun z => ?_⟩
    by_cases h : z∈SAT.language
    · rw [(cardinal b s z).1];split
      · exact small z h ‹_›
      exact le_rfl
    rw [off z h];decide
  intro u f small
  apply (inherits SAT.NPHard_language).2
  refine ⟨_,v,_,f.add (UnaryFn.const 1),fun z => ?_⟩
  by_cases h : z∈SAT.language
  · rw [(cardinal b s z).1];split
    · exact (small z h ‹_›).trans (Nat.le_succ _)
    exact Nat.le_add_left _ _
  rw [off z h];exact Nat.zero_le _

theorem original (b : ∀ x, Built x (g x)) (p : Public d)
    (s : ∀ x, sound x (g x) (d x)) :
    ((∀ z∈SAT.language, (surplus (word z) (g (word z)) d).card ≤ 1) → UP=NP) ∧
    (∀ u, UnaryFn u →
      (∀ z∈SAT.language, (surplus (word z) (g (word z)) d).card ≤ u z) → FewP=NP) := by
  have e (z) := (exact b s z).2.1
  exact ⟨fun h => (squeeze b p s).1 (fun z t _ => (e z).trans (h z t)),
    fun u f h => (squeeze b p s).2 u f (fun z t _ => (e z).trans (h z t))⟩

end
end KnotRoundTrip.Next.Ambiguity
