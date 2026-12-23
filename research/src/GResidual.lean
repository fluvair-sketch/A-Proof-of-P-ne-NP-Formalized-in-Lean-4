import GLast

/-! Eliminate the adjusted-gate notation from the obstruction on a
positive input. There is exactly one compulsory inverse word at the
actual K15 hole. The exponent left over counts *other*, nonfallback
positive candidates declined by the original public rule. -/
namespace KnotRoundTrip.Next.TwistWord
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (Built Public marks ports allowed)
open Stars (W live)
open Plain (sound price)
open Weave.OddCube (Corner)
open Register (origin)
open scoped Classical
noncomputable section
def positive (x : W) (d : Register.Gate) := (ports x).filter fun a =>
  a≠origin x ∧ Sign.normal x a ∧ d x a=true
def surplus (x y : W) (d : Register.Gate) :=
  (positive x d).filter (live y)

variable {x y : W} {d : Register.Gate}
theorem support (x : W) (d : Register.Gate) :
    marks x (adjusted d x)=insert (origin x) (positive x d) := by
  ext a
  rw [marks,Finset.mem_filter,Finset.mem_insert,positive,Finset.mem_filter]
  by_cases z : a = origin x
  · subst a
    exact iff_of_true ⟨allowed.mpr List.length_replicate,
      Bool.and_eq_true_iff.mpr ⟨Guard.root _ _,decide_eq_true ⟨Thread.fallback _,Or.inl rfl⟩⟩⟩ (.inl rfl)
  have e : Thread.standard x a=false := decide_eq_false z
  rw [adjusted,Sign.lift,Sign.cut,Guard.extra,e,Bool.or_false,Bool.and_eq_true_iff,decide_eq_true_iff]
  simp [z,and_comm]

theorem oriented (b : Built x y) (d : Register.Gate) :
    index x d=((∑ a∈ports x, Plain.weight y a : ℕ):ℤ)-((positive x d).card:ℤ) := by
  have a := Sign.balance x (Guard.extra d x)
  change index x d+((marks x (adjusted d x)).card:ℤ)=
    if origin x∈marks x (adjusted d x) then 2 else 0 at a
  have no : origin x ∉positive x d := fun t => (Finset.mem_filter.mp t).2.1 rfl
  rw [support,Finset.card_insert_of_notMem no,ite_eq_left (Finset.mem_insert_self ..)] at a
  rw [Plain.unit b]
  omega

theorem separate (b : Built x y) (s : sound x y (d x))
    (yes : x∈ThreeSAT.language) {a : W} (q : Shores.hole y a) :
    positive x d=insert a (surplus x y d) ∧ a∉surplus x y d ∧
    (surplus x y d ⊆ Plain.discarded x y (d x)) := by
  have best := (Thread.missing b _).mp q
  have notRoot : a≠origin x := by
    intro e
    have h := (Thread.answer best).1.mpr yes
    rw [e,origin,Shores.repeated_side] at h;contradiction
  have u : a∈positive x d := Finset.mem_filter.mpr
    ⟨allowed.mpr best.1.1,notRoot,Sign.normalized best,Plain.says_no b q _ s⟩
  refine ⟨?_,fun h => q.2 (Finset.mem_filter.mp h).2,?_⟩
  · ext v
    rw [Finset.mem_insert,surplus,Finset.mem_filter]
    constructor
    · intro m
      by_cases t : live y v
      · exact Or.inr ⟨m,t⟩
      have entry := allowed.mp (Finset.mem_filter.mp m).1
      exact Or.inl ((Thread.singleton b q _).mp ⟨(b.2.1 _).mpr entry,t⟩)
    rintro (rfl|⟨m,_⟩)
    · exact u
    exact m
  · intro v h
    obtain ⟨m,p⟩ := Finset.mem_filter.mp h
    obtain ⟨addr,_,_,refusal⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨addr,refusal,p⟩

theorem exact (b : Built x y) (s : sound x y (d x)) (yes : x∈ThreeSAT.language)
    (i : Corner) :
    index x d= -((surplus x y d).card:ℤ) ∧
    price x y (adjusted d x)=3+2*(surplus x y d).card ∧
    1+2*(surplus x y d).card≤price x y (d x) ∧
    Brunnian.magnus 4 (whole x y d i)= -((surplus x y d).card:ℤ) ∧
    Jones.Laurent.Coefficient (gain x y d i) (-48*((surplus x y d).card:ℤ)^2) ∧
    (Brunnian.groupWord (whole x y d i)=1 ↔ surplus x y d=∅) ∧
    (gain x y d i=0 ↔ surplus x y d=∅) := by
  obtain ⟨a,h,_⟩ := Thread.unique b
  obtain ⟨rows,out,le⟩ := separate b s yes h
  have val := oriented b d
  have amount := Finset.card_le_card le
  have p := paid b s
  rw [Plain.unit b,rows,Finset.card_insert_of_notMem out] at val
  have e : index x d= -((surplus x y d).card:ℤ) := by omega
  have z : index x d=0 ↔ surplus x y d=∅ := by
    rw [←Finset.card_eq_zero];omega
  refine ⟨e,by omega,by rw [Plain.amount b];omega,(entry b d i).trans e,?_,
    (collapse b _ _).2.trans z,(collapse b _ _).1.trans z⟩
  have t := coefficient b d i
  rwa [e,neg_sq] at t

theorem signs (b : Built x y) (s : sound x y (d x)) (i : Corner) :
    (Brunnian.magnus 4 (whole x y d i)≤0 ↔ x∈ThreeSAT.language) ∧
    (x∉ThreeSAT.language → index x d=1 ∧
      Jones.Laurent.Coefficient (gain x y d i) (-48)) := by
  refine ⟨(squared b s i).2.2,fun no => ?_⟩
  have off : positive x d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a h
    obtain ⟨_,ne,t,_⟩ := Finset.mem_filter.mp h
    have sat := t.1.2.resolve_left ne
    exact no ((ThreeSAT.mem_language_iff_witness _).mpr ⟨_,sat.2⟩)
  have e := oriented b d
  rw [Plain.unit b,off,Finset.card_empty,Nat.cast_zero,sub_zero,Nat.cast_one] at e
  have c := coefficient b d i
  rw [e,one_pow,mul_one] at c
  exact ⟨e,c⟩

end
end KnotRoundTrip.Next.TwistWord
