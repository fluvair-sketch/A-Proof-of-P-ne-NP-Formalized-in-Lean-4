import PlainTrace

/-! One predicate with the quantifiers in the order:
for every fixed observation level and required number of disjoint
conflicts, some satisfiable source makes EVERY genuine continuation
of the public all-zero address contain that many conflicts. -/
namespace BarrierRoundTrip.Plain.Trace
open Complexity
open Stars (W vertex edge live)
open Thread (Built)
open Shores (SAT3 repeated)
open Recovery (pulse done Win win_succ)
open PNP.TriangleSimulation (signature)
open SAT.ThreeSAT (Witness)
open scoped Classical
noncomputable section

private theorem win_done {S : List Language} {n : ℕ} {z : W} (h : z ∈ done) :
    z ∈ Win S n := by
  cases n with
  | zero => exact h
  | succ n => exact (win_succ _ _ _).mpr (Or.inl h)

theorem every {x p w : W} {k n : ℕ} (cert : Witness x w) (pre : p <+: w)
    (dead : pair x p ∉ Win (Palette.menu k) n) :
    chain (label k x) p w n := by
  have size := SAT.ThreeSAT.witness_length_le _ _ cert
  induction n generalizing p with
  | zero => exact pre
  | succ n ih =>
    have blocked (H : Language) (mem : H ∈ Palette.menu k) (j : ℕ) (le : j ≤ w.length) :
        (pulse H)^[j] (pair x p) ∉ Win (Palette.menu k) n ∧
        ∀ b : Bool, (pulse H)^[j] (pair x p) ++ [b] ∉ Win (Palette.menu k) n := by
      have cap : j ≤ (pairFst (pair x p)).length+1 := by rw [pairFst_pair];exact le.trans size
      exact ⟨fun yes => dead ((win_succ _ _ _).mpr (Or.inr ⟨H,mem,j,cap,Or.inl yes⟩)),
        fun b yes => dead ((win_succ _ _ _).mpr (Or.inr ⟨H,mem,j,cap,Or.inr ⟨b,yes⟩⟩))⟩
    have bad : ¬clean (label k x) p w := by
      intro ok
      obtain ⟨H,mem,i,le,may⟩ := follow pre ok
      apply (blocked H mem i le).1
      apply win_done
      rcases may with doneNow | eq
      · exact doneNow
      · rw [eq];exact (mem_pairLang_pair Witness x w).mpr cert
    obtain ⟨u,v,b,pairing,clear⟩ := earliest bad
    have pv : p <+: v := pairing.1.trans ((List.prefix_append u [b]).trans pairing.2.1)
    obtain ⟨H,mem,i,le,may⟩ := follow pv clear
    have cannot := blocked H mem i (le.trans (order pairing).2.2.le)
    rcases may with doneNow | eq
    · exact (cannot.1 (win_done doneNow)).elim
    · refine ⟨u,v,b,pairing,ih pairing.2.2.1 ?_⟩
      have miss := cannot.2 (!b)
      rw [eq,show pair x v ++ [!b] = pair x (v++[!b]) from List.append_assoc _ _ _] at miss
      exact miss

def start (x : W) := Stars.stem (repeated x false)
def entry (g : W → W) (x : W) := pair (pairFst (g x)) (start x)
theorem entry_fp {g : W → W} (fp : g ∈ FP) : entry g ∈ FP :=
  mem_FP_pair (mem_FP_comp fp pairFst_mem_FP)
    (Cobham.appendFn_mem_FP (constFn_mem_FP _) (Shores.repeated_fp false))

theorem missing {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) (ne : P ≠ NP)
    (k n : ℕ) : ∃ x ∈ SAT3, entry g x ∉ Win (Palette.menu k) n := by
  by_contra! all
  have quick := mem_P_preimage (entry_fp fp) (Recovery.poly (Palette.menu k) (Palette.legal k) n)
  have eq : SAT3 = entry g ⁻¹' Win (Palette.menu k) n := by
    ext x
    refine ⟨all x,fun win => (zero_live (ok x)).mp ?_⟩
    have v := ((ok x).2.1 (repeated x false)).mpr List.length_replicate
    obtain ⟨w,h⟩ := FirstLoss.sound _ _ (pairFst (g x),start x) win
    exact ⟨w,v,h⟩
  apply ne
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  change SAT3 ∈ P
  rwa [eq]

/-- A single satisfiable instance. The witness is universally quantified,
so it need not be chosen after a policy or an error record. -/
def obstruction (g : W → W) (k n : ℕ) :=
  ∃ x ∈ SAT3, live (g x) (repeated x false) ∧
    ∀ w, edge (g x) (repeated x false) w →
      chain (label k (pairFst (g x))) (start x) w n

theorem forced {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) (ne : P ≠ NP)
    (k n : ℕ) : obstruction g k n := by
  obtain ⟨x,sat,miss⟩ := missing fp ok ne k n
  exact ⟨x,sat,(zero_live (ok x)).mpr sat,fun w e => every e.2.1 e.2.2 miss⟩

def rightChild : Language := {z | PNP.PrefixLanguage.Live (pairFst z) (pairSnd z++[true])}
theorem right_np : rightChild ∈ NP := by
  have f := mem_FP_pair pairFst_mem_FP
    (Cobham.appendFn_mem_FP pairSnd_mem_FP (constFn_mem_FP [true]))
  have equality : rightChild = (fun z => pair (pairFst z) (pairSnd z ++ [true])) ⁻¹'
      PNP.PrefixLanguage.language := by
    ext z
    exact (mem_pairLang_pair PNP.PrefixLanguage.Live _ _).symm
  rw [equality]
  exact mem_NP_preimage f PNP.PrefixLanguage.mem_NP

private theorem before (p u v : W) : p++false::u < p++true::v := by
  induction p with
  | nil => exact List.Lex.rel (by decide)
  | cons _ _ ih => exact List.Lex.cons ih

theorem maximal {x p : W} (yes : PNP.PrefixLanguage.Live x p) :
    ∃ w, Witness x w ∧ p <+: w ∧
      ∀ u b, occurs p w u b → (pair x u ∈ rightChild ↔ b=true) := by
  let s := keySet (x.length+1) (fun w => Witness x w ∧ p <+: w)
  have mem (w : W) : w ∈ s ↔ Witness x w ∧ p <+: w := by
    unfold s
    rw [mem_keySet]
    exact ⟨And.right,fun h => ⟨SAT.ThreeSAT.witness_length_le _ _ h.1,h⟩⟩
  obtain ⟨z,hz⟩ := yes
  have nonempty : s.Nonempty := ⟨z,(mem _).mpr hz⟩
  let w := s.max' nonempty
  have hw := (mem w).mp (Finset.max'_mem s nonempty)
  refine ⟨w,hw.1,hw.2,fun u b hit => ?_⟩
  simp only [rightChild,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · rintro ⟨v,cert,pre⟩
    have pc := hit.1.trans ((List.prefix_append _ _).trans pre)
    have le : v ≤ w := Finset.le_max' s _ ((mem v).mpr ⟨cert,pc⟩)
    cases b
    · obtain ⟨a,ha⟩ := hit.2
      obtain ⟨c,hc⟩ := pre
      rw [← ha,← hc,List.append_assoc,List.append_assoc] at le
      exact (not_lt_of_ge le (before u a c)).elim
    · rfl
  · rintro rfl
    exact ⟨w,hw.1,hit.2⟩

theorem clean_if (eq : P = NP) :
    ∃ k, ∀ x p, PNP.PrefixLanguage.Live x p →
      ∃ w, Witness x w ∧ p <+: w ∧ clean (label k x) p w := by
  obtain ⟨k,cap⟩ := (FixedTests.test_iff rightChild).mp (eq.symm ▸ right_np)
  refine ⟨k,fun x p yes => ?_⟩
  obtain ⟨w,h,pre,all⟩ := maximal yes
  refine ⟨w,h,pre,?_⟩
  rintro ⟨u,v,b,h1,h2,h3,e⟩
  have pv := h1.trans ((List.prefix_append _ _).trans h2)
  have real : pair x u ∈ rightChild ↔ pair x v ∈ rightChild :=
    decide_eq_decide.mp (cap.constant_on_types (u:=pair x u) (v:=pair x v) e)
  rw [all _ b ⟨h1,h2.trans ((List.prefix_append _ _).trans h3)⟩,all _ (!b) ⟨pv,h3⟩] at real
  cases b <;> simp at real

theorem equivalence {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    ((∀ k n, obstruction g k n) ↔ P ≠ NP) ∧
    ((∀ k, obstruction g k 1) ↔ P ≠ NP) := by
  have one : (∀ k, obstruction g k 1) → P ≠ NP := by
    intro h eq
    obtain ⟨k,good⟩ := clean_if eq
    obtain ⟨x,_,⟨z,v,cert,pre⟩,each⟩ := h k
    obtain ⟨w,proof,p,none⟩ := good (pairFst (g x)) (start x) ⟨z,cert,pre⟩
    obtain ⟨a,c,b,hit,_⟩ := each w ⟨v,proof,p⟩
    exact none ⟨_,_,_,hit⟩
  exact ⟨⟨fun a => one (fun k => a k 1),forced fp ok⟩,
    ⟨one,fun ne k => forced fp ok ne k 1⟩⟩
end
end BarrierRoundTrip.Plain.Trace
#print axioms BarrierRoundTrip.Plain.Trace.every
#print axioms BarrierRoundTrip.Plain.Trace.missing
#print axioms BarrierRoundTrip.Plain.Trace.clean_if
#print axioms BarrierRoundTrip.Plain.Trace.equivalence
