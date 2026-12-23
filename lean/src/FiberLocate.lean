import FiberJoin

/-! A public algorithm need not distinguish the two ends. An arbitrary
polynomial list containing just ONE endpoint suffices, even if every
other entry is a decoy and no location mark is supplied. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Shores (SAT3 span side repeated)
open Stars (W)
open scoped Classical
noncomputable section

def gap (y a : W) := marked y a ≠ marked y (flip a)

theorem endpoints {x y h : W} (ok : Built x y) (hole : Shores.hole y h) (a : W) :
    gap y a ↔ a=h ∨ a=flip h := by
  have eq := odd_support ok hole (chain y flip) opened (returned y) (lap _ _) a
  rw [Route.telescope,lap] at eq
  exact Iff.trans ((by decide : ∀ p q : Bool, p≠q ↔ (p ^^ q)=true)
    (marked y a) (marked y (flip a))) eq

theorem real_gap {x y : W} (ok : Built x y) (a : W) :
    gap y a ↔ (chain y flip).joint (checkpoints y) a = true := by
  obtain ⟨h,v,_⟩ := unique ok
  exact (endpoints ok v a).trans (actual_twist ok v a).2.2.symm

theorem pinpoints {x y a : W} (ok : Built x y) (found : gap y a) :
    verifies x a ↔ x ∈ SAT3 := by
  obtain ⟨h,v,_⟩ := unique ok
  have yes := raw_pair ok v
  rcases (endpoints ok v a).mp found with rfl | rfl
  · exact yes.2.1
  · exact yes.2.2.1

theorem neither_needs_order {x y : W} (ok : Built x y) (a : W) :
    gap y a ↔ Shores.hole y a ∨ Shores.hole y (flip a) := by
  obtain ⟨h,v,_⟩ := unique ok
  rw [endpoints ok v,singleton ok v,singleton ok v]
  have e : a = flip h ↔ flip a=h :=
    ⟨fun t => (congrArg flip t).trans (twice h),
      fun t => (twice a).symm.trans (congrArg flip t)⟩
  rw [e]

def Locator (g : W → W) := ∃ f ∈ FP, ∀ x, gap (g x) (f x)

def ListLocator (g : W → W) :=
  ∃ (m : W → ℕ), UnaryFn m ∧ ∃ f ∈ FP,
    ∀ x, ∃ i < m x, gap (g x) (f (pair x (List.replicate i true)))

theorem many {g : W → W} (one : Locator g) : ListLocator g := by
  obtain ⟨f,fp,h⟩ := one
  exact ⟨fun _ => 1,UnaryFn.const _,f ∘ pairFst,mem_FP_comp pairFst_mem_FP fp,
    fun x => ⟨0,Nat.zero_lt_one,by simp only [Function.comp_apply,pairFst_pair];exact h x⟩⟩

theorem decide_from_list {g : W → W} (ok : ∀ x, Built x (g x)) (list : ListLocator g) :
    P = NP := by
  obtain ⟨m,hm,f,fp,hit⟩ := list
  have read := Suffix.exists_fp hm (verifies_fp pairFst_mem_FP fp)
  apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  apply read.of_iff
  intro x
  simp only [pairFst_pair]
  constructor
  · rintro ⟨i,_,v⟩
    exact (SAT.ThreeSAT.mem_language_iff_witness x).mpr ⟨_,v⟩
  · intro yes
    obtain ⟨i,small,t⟩ := hit x
    exact ⟨i,small,(pinpoints (ok x) t).mpr yes⟩

theorem locate {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) (eq : P = NP) :
    Locator g := by
  obtain ⟨f,poly,find⟩ := Stars.find_of_eq eq
  refine ⟨_,mem_FP_comp fp poly,fun x => ?_⟩
  have yes := (original_domain (ok x)).1.2.1
  have v : Shores.hole (g x) (f (g x)) := find _ yes
  exact (endpoints (ok x) v _).mpr (Or.inl rfl)

theorem locator_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (Locator g ↔ P = NP) ∧ (ListLocator g ↔ P = NP) :=
  ⟨⟨fun h => decide_from_list ok (many h),locate fp ok⟩,
    ⟨decide_from_list ok,fun eq => many (locate fp ok eq)⟩⟩

theorem zero_case {x : W} (no : x ∉ SAT3) : best x (repeated x false) := by
  refine ⟨fallback _,fun a h => ?_⟩
  rcases h.2 with e | ⟨_,yes⟩
  · exact e.le
  · exact (no ((SAT.ThreeSAT.mem_language_iff_witness x).mpr ⟨_,yes⟩)).elim

/-- Canonical negative test. The empty address can never be a gap,
since the flip on [] fixes it. This guards against encodings of a
valid empty payload when the all-zero address is queried. -/
def watch (x : W) :=
  if verifies x (repeated x false) then [] else repeated x false

theorem watch_fp : watch ∈ FP :=
  (verifies_fp id_mem_FP (Shores.repeated_fp false)).ite_mem_FP
    (constFn_mem_FP _) (Shores.repeated_fp false)

theorem watch_iff {x y : W} (ok : Built x y) : gap y (watch x) ↔ x ∉ SAT3 := by
  unfold watch
  split
  · rename_i h
    have yes := (SAT.ThreeSAT.mem_language_iff_witness x).mpr ⟨_,h⟩
    exact ⟨fun t => (t rfl).elim,fun no => (no yes).elim⟩
  · rename_i h
    refine ⟨fun p sat => h ((pinpoints ok p).mpr sat),fun no => ?_⟩
    have v := (missing ok _).mpr (zero_case no)
    exact (endpoints ok v _).mpr (Or.inl rfl)

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.real_gap
#print axioms BarrierRoundTrip.Thread.pinpoints
#print axioms BarrierRoundTrip.Thread.locator_iff
#print axioms BarrierRoundTrip.Thread.watch_iff
