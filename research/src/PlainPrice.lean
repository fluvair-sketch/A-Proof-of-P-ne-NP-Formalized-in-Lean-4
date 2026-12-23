import PlainReturn

/-! Accounting for the two transitions in the ordinary (unflipped)
circuit. At a supplied address d=true means the middle declines to
claim an active second channel. Soundness forbids fabricated positives.
The cost counts invalid equalities, never time or gate complexity. -/
namespace BarrierRoundTrip.Plain
open Complexity
open Stars (W vertex live)
open Thread (ports allowed Built Strong marked bit Public retained)
open scoped Classical
noncomputable section

def priceAt (y : W) (d : W → Bool) (a : W) := bit (d a) + bit (d a ^^ marked y a)
def price (x y : W) (d : W → Bool) := ∑ a ∈ ports x, priceAt y d a
def discarded (x y : W) (d : W → Bool) := (ports x).filter (fun a => d a=true ∧ live y a)
def sound (x y : W) (d : W → Bool) := ∀ a ∈ ports x, d a=false → live y a
def matching (x y : W) (d : W → Bool) := ∀ a ∈ ports x, d a=marked y a

theorem actual {x y : W} (b : Built x y) (d : W → Bool) {a : W} (q : a ∈ ports x) :
    priceAt y d a = weight y a + 2*(if d a=true ∧ live y a then 1 else 0) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have v := (b.2.1 _).mpr (allowed.mp q)
  have atH : ¬live y a ↔ a=h := (and_iff_right v).symm.trans (Thread.singleton b u a)
  rw [priceAt,numeric b u q,marked,Thread.singleton b u]
  by_cases eq : a=h
  · cases e : d a <;> simp [bit,eq,u.2]
  · have yes := not_not.mp (mt atH.mp eq)
    cases e : d a <;> simp [bit,eq,yes]

theorem amount {x y : W} (b : Built x y) (d : W → Bool) :
    price x y d = 1+2*(discarded x y d).card := by
  have count : (∑ a ∈ ports x, if d a=true ∧ live y a then 1 else 0) =
      (discarded x y d).card := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rfl
  rw [price,Finset.sum_congr rfl (fun _ q => actual b d q),Finset.sum_add_distrib,
    ← Finset.mul_sum,unit b,count]

theorem cheapest {x y : W} (b : Built x y) (d : W → Bool) :
    price x y d=1 ↔ ∀ a ∈ ports x, live y a → d a=false := by
  rw [amount b]
  have e : 1+2*(discarded x y d).card=1 ↔ discarded x y d=∅ := by
    rw [← Finset.card_eq_zero];omega
  rw [e,Finset.eq_empty_iff_forall_notMem]
  simp only [discarded,Finset.mem_filter,not_and]
  exact forall_congr' fun a => forall_congr' fun _ =>
    (by cases d a <;> simp)

theorem tight {x y : W} (b : Built x y) (d : W → Bool) :
    sound x y d ∧ price x y d=1 ↔ matching x y d := by
  rw [cheapest b]
  constructor
  · rintro ⟨s,t⟩ a q
    have v := (b.2.1 _).mpr (allowed.mp q)
    by_cases h : live y a
    · rw [t _ q h,marked,decide_eq_false (fun bad => bad.2 h)]
    · rw [marked,decide_eq_true (show Shores.hole y a from ⟨v,h⟩)]
      cases e : d a
      · exact (h (s _ q e)).elim
      · rfl
  · intro h
    constructor
    · intro a q no
      have v := (b.2.1 _).mpr (allowed.mp q)
      rw [h a q,marked] at no
      exact Classical.byContradiction fun miss => (of_decide_eq_false no) ⟨v,miss⟩
    · intro a q hit
      rw [h a q,marked,decide_eq_false (fun bad => bad.2 hit)]

theorem deferral {x y : W} (b : Built x y) :
    price x y (fun _ => false)=1 ∧ ¬sound x y (fun _ => false) := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  exact ⟨(cheapest b _).mpr (fun _ _ _ => rfl), fun good =>
    u.2 (good h (allowed.mpr ((b.2.1 _).mp u.1)) rfl)⟩

theorem says_no {x y h : W} (b : Built x y) (u : Shores.hole y h) (d : W → Bool)
    (s : sound x y d) : d h=true := by
  cases e : d h
  · exact (u.2 (s h (allowed.mpr ((b.2.1 _).mp u.1)) e)).elim
  · rfl

def Precise (g : W → W) :=
  ∃ d, Public d ∧ ∀ x, sound x (g x) (d x) ∧ price x (g x) (d x) < 3

theorem precise_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    Precise g ↔ P = NP := by
  constructor
  · rintro ⟨d,fast,all⟩
    apply SAT.ThreeSAT.NPHard_language.P_eq_NP_of_mem_P
    apply FPPred.mem_P
    apply (fast.comp (mem_FP_pair id_mem_FP (Shores.repeated_fp false))).not.of_iff
    intro x
    obtain ⟨s,small⟩ := all x
    have cost : price x (g x) (d x) = 1 := by rw [amount (ok x)] at small ⊢;omega
    have p : Shores.repeated x false ∈ ports x := allowed.mpr List.length_replicate
    have v := ((ok x).2.1 _).mpr (allowed.mp p)
    rw [pairFst_pair,pairSnd_pair,id_eq,(tight (ok x) (d x)).mp ⟨s,cost⟩ _ p,
      marked,decide_eq_true_iff,Shores.hole,and_iff_right v,not_not]
    exact zero_live (ok x)
  · intro eq
    have read := (Thread.middle_iff.mpr eq).comp
      (mem_FP_pair (mem_FP_comp pairFst_mem_FP fp) pairSnd_mem_FP)
    have quick : Public (fun x => marked (g x)) := read.of_iff
      (fun z => by simp only [Function.comp_apply,Thread.middle_eq])
    refine ⟨_,quick,fun x => ?_⟩
    obtain ⟨s,c⟩ := (tight (ok x) _).mpr (show matching x (g x) (marked (g x))
      from fun _ _ => rfl)
    exact ⟨s,by rw [c];decide⟩

theorem separate {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    (∀ d, Public d → (∀ x, sound x (g x) (d x)) →
      ∃ x, 3 ≤ price x (g x) (d x)) ↔ P ≠ NP := by
  constructor
  · intro hard eq
    obtain ⟨d,p,h⟩ := (precise_iff fp ok).mpr eq
    obtain ⟨x,le⟩ := hard d p (fun x => (h x).1)
    exact (Nat.not_le_of_lt (h x).2) le
  · intro ne d p s
    by_contra! no
    exact ne ((precise_iff fp ok).mp ⟨d,p,fun x => ⟨s x,no x⟩⟩)

theorem low_bound {x y : W} (b : Strong x y) (d : W → Bool)
    (low : Thread.ConstantOn 2 x y d) (s : sound x y d) :
    2^(x.length+4) ≤ price x y d + 1 := by
  obtain ⟨h,u,_⟩ := Thread.unique b.1
  have p := allowed.mpr ((b.1.2.1 _).mp u.1)
  have keep : retained x d := ⟨h,p,says_no b.1 u d s⟩
  have sub : Thread.marks x d ⊆ insert h (discarded x y d) := by
    intro a mem
    obtain ⟨q,yes⟩ := Finset.mem_filter.mp mem
    by_cases e : a=h
    · exact Finset.mem_insert.mpr (Or.inl e)
    · have v := (b.1.2.1 _).mpr (allowed.mp q)
      have hit := Classical.byContradiction (fun no : ¬live y a =>
        e ((Thread.unique b.1).unique ⟨v,no⟩ u))
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨q,yes,hit⟩))
  have count := ((Thread.many_marks b d low keep).trans (Finset.card_le_card sub)).trans
    (Finset.card_insert_le _ _)
  rw [amount b.1,show x.length+4=x.length+3+1 by omega,Nat.pow_succ]
  omega
end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.amount
#print axioms BarrierRoundTrip.Plain.tight
#print axioms BarrierRoundTrip.Plain.precise_iff
#print axioms BarrierRoundTrip.Plain.separate
#print axioms BarrierRoundTrip.Plain.low_bound
