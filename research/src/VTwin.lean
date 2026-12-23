import VRead

/-! Exact cost of the promise that every input has a uniquely forced
direction. For any two NP languages, one board per length suffices
to realize them as the two length-one extension relations. -/
namespace KnotRoundTrip.Next.Batch
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open Ports (Bits)
open scoped Classical
noncomputable section
variable {A B L : Language} {q : Bits → Query} {g : Bits → Bits}

def route (A B : Language) : Language :=
  {z | if Assignment.get (pairSnd z) 1 then pairFst z∈B else pairFst z∈A}

theorem routed (a : A∈NP) (b : B∈NP) : route A B∈NP := by
  obtain ⟨f,hf,yes⟩ := ThreeSAT.NPHard_language A a
  obtain ⟨k,hk,no⟩ := ThreeSAT.NPHard_language B b
  let t (z : Bits) := if Assignment.get (pairSnd z) 1 then k (pairFst z) else f (pairFst z)
  have fast : t∈FP := (FPPred.getBit pairSnd_mem_FP (UnaryFn.const 1)).ite_mem_FP
    (mem_FP_comp pairFst_mem_FP hk) (mem_FP_comp pairFst_mem_FP hf)
  have same : route A B=t ⁻¹' ThreeSAT.language := by
    ext z
    simp only [route,t,Set.mem_ofPred_eq,Set.mem_preimage]
    split
    · exact no _
    exact yes _
  rw [same];exact mem_NP_preimage fast ThreeSAT.language_mem_NP

theorem access (A B : Language) (z : Bits) (b : Bool) :
    token z b∈route A B ↔ if b then z∈B else z∈A := by
  simp only [token,route,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  rfl

theorem two_sides (a : A∈NP) (b : B∈NP) :
    ∃ g, Prints (route A B) g ∧ ∀ z,
      (yes (child (query g z) false) ↔ z∈A) ∧ (yes (child (query g z) true) ↔ z∈B) := by
  obtain ⟨g,p⟩ := printer (routed a b)
  exact ⟨g,p,fun z => ⟨(kids p _ _).trans (access _ _ _ false),
    (kids p _ _).trans (access _ _ _ true)⟩⟩

def determines (L : Language) (q : Bits → Query) :=
  (fun z => packed (q z))∈FP ∧ ∀ z, Forced (q z) (decide (z∈L))

theorem both_np (h : determines L q) : L∈NP ∩ coNP := by
  have test (b : Bool) : {z | yes (child (q z) b)}∈NP := by
    have fast := Cobham.appendFn_mem_FP h.1 (constFn_mem_FP [b])
    have eq : {z | yes (child (q z) b)}=(fun z => packed (q z)++[b]) ⁻¹'
        PNP.PrefixLanguage.language := by
      ext z
      change yes (child (q z) b) ↔ packed (q z)++[b]∈PNP.PrefixLanguage.language
      have id : packed (q z)++[b]=pair (q z).1 ((q z).2++[b]) := List.append_assoc _ _ _
      rw [id]
      exact (mem_pairLang_pair PNP.PrefixLanguage.Live _ _).symm
    rw [eq];exact mem_NP_preimage fast PNP.PrefixLanguage.mem_NP
  have left : L={z | yes (child (q z) true)} := by
    ext z;rw [Set.mem_ofPred_eq,(h.2 z).2 true,eq_comm,decide_eq_true_eq]
  have right : Lᶜ={z | yes (child (q z) false)} := by
    ext z;rw [Set.mem_compl_iff,Set.mem_ofPred_eq,(h.2 z).2 false,eq_comm,decide_eq_false_iff_not]
  exact ⟨left.symm ▸ test true,mem_complClass.mpr (by rw [right];exact test false)⟩

theorem total (L : Language) :
    L∈NP ∩ coNP ↔ ∃ g, Prints (route Lᶜ L) g ∧ determines L (query g) := by
  refine ⟨fun h => ?_,fun ⟨_,_,d⟩ => both_np d⟩
  obtain ⟨g,p⟩ := printer (routed (mem_complClass.mp h.2) h.1)
  refine ⟨g,p,uniform p none,fun z => (forced p _ _).mpr (fun i => ?_)⟩
  rw [access]
  by_cases e : z∈L <;> cases i <;> simp [e]

theorem recover_output (p : Prints L g) (A : Language) :
    A∈P ↔ ∃ k, ∃ r : List ℕ → Bool, ∀ z, r (view k (query g z))=true ↔ z∈A := by
  constructor
  · intro h
    have ap : FPPred (fun z => z∈A) := exists_decisionFn_of_mem_P h
    have t : decode ⁻¹' A∈P := FPPred.mem_P (ap.comp decode_fp)
    obtain ⟨k,r,d⟩ := (test_iff _).mp t
    refine ⟨k,r,fun z => ?_⟩
    change r (PNP.TriangleSimulation.signature k (packed (role g z none)))=true ↔ _
    rw [d,decide_eq_true_iff,Set.mem_preimage,recover p]
  rintro ⟨k,r,d⟩
  apply FPPred.mem_P
  exact ((FixedTests.read k (fun w => r w=true)).comp (uniform p none)).of_iff d

end
end KnotRoundTrip.Next.Batch
