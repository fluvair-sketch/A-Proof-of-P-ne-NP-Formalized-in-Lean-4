import FourthRead

/-! Here we charge the ORIGINAL ledger twice, once on the all-positive family and once on the pinned formula printed from its middle word. No prices are assigned by a topological convention. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open PNP.Replay
open BarrierRoundTrip.Positive (self)
open BarrierRoundTrip.Positive.Lap (ledger precision fullPrice solved missed missed_iff
  settle reliable strict_on_first source_settlement)
def issue (x : W) := question (middle x)
theorem issue_fp : issue∈FP := mem_FP_comp first_fp question_fp
theorem root (x : W) : issue x∈ThreeSAT.language ↔ x∈SAT.language := (shared x).2.1
theorem complete_issue :
    (∃ f∈FP, ∀ x, issue x∉missed f) ↔ P=NP := by
  constructor
  · rintro ⟨f,u,h⟩
    have r : SAT.language ≤ₚ solved f := by
      refine ⟨issue,issue_fp,fun x => ?_⟩
      rw [←root x]
      exact ⟨fun v => Classical.byContradiction fun t =>
        h x ((missed_iff f _).mpr ⟨v,t⟩),
        fun g => (BarrierRoundTrip.Boundary.safe_iff _).mp (reliable u).2 g⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P (reliable u).1)
  intro h
  obtain ⟨H,_,g,r⟩ := Scope.Arity.efficient.mpr h
  exact ⟨_,r.1,fun _ => Scope.Arity.no_miss g _⟩

def discount (f : W → W) (x : W) :=
  (ledger f (issue x)).first.price (precision (issue x))<fullPrice (issue x)

theorem precise (f : W → W) (x : W) :
    discount f x ↔ x∈SAT.language ∧ issue x∉solved f := by
  rw [discount,strict_on_first,missed_iff,←root x]
theorem exact_side (f : W → W) (x : W) :
    discount f x ↔ windingAt (middle x) true={0} ∧ issue x∉solved f := by
  rw [precise,(exact_pair x).2]
  by_cases p : x∈SAT.language
  · simp [p]
  have q : (Set.univ : Set ℤ)≠{0} :=
    fun g => (by decide : (1:ℤ)≠0) (Set.mem_singleton_iff.mp
      (g ▸ (Set.mem_univ 1 : (1:ℤ)∈Set.univ)))
  simp [p,q]
theorem protected_price (f : W → W) (x : W) (p : oddSlot (middle x)) :
    let u := ledger f (issue x)
    let q := precision (issue x)
    Accurate u q ∧ u.first.price q=fullPrice (issue x) ∧ u.second.price q=0 ∧
    u.total q=fullPrice (issue x) := by
  have none : ¬discount f x := fun h => (pin_slot x).mp p ((precise _ _).mp h).1
  obtain ⟨a,_,_,_,_,e,_⟩ := settle f (issue x)
  have ge := not_lt.mp none
  refine ⟨a,?_,?_,e⟩ <;> rw [Book.total] at e <;> omega

theorem action (x : W) :
    (discount self x ↔ ¬oddSlot (middle x)) ∧
    (discount self x ↔ slots (middle x) true=20) ∧
    (discount self x ↔ ∃ f : W → W, discount f x) := by
  have e : discount self x ↔ x∈SAT.language := by
    rw [discount,strict_on_first,BarrierRoundTrip.Positive.Lap.copy_example]
    exact root _
  rw [e,pin_slot,(counts x).2]
  refine ⟨by simp,by split <;> simp_all,fun h => ⟨_,e.mpr h⟩,?_⟩
  exact fun ⟨f,p⟩ => ((precise f _).mp p).1

theorem compensated (s : PNP.Weaving.Supply) (f : W → W) (x : W) :
    let u := LapPrice.joint s (ledger f (issue x))
    let q := precision (issue x)
    u.precise q ∧ u.charge q=fullPrice (issue x) ∧
      (0<u.second.price q ↔ discount f x) ∧
      (0<u.second.price q → windingAt (middle x) true={0}) := by
  obtain ⟨a,e,_,_,_⟩ := source_settlement s f (issue x)
  have g : 0<(ledger f (issue x)).second.price (precision (issue x)) ↔ discount f x := by
    have h := (settle f (issue x)).2.2.2.2.2.1
    unfold discount
    rw [Book.total] at h;omega
  exact ⟨a,e,g,fun h => ((exact_side _ _).mp (g.mp h)).1⟩

theorem remaining :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ f∈FP, ∃ x, windingAt (middle x) true={0} ∧ discount f x := by
  rw [BarrierRoundTrip.Positive.Lap.r1_strength,Ne,←complete_issue]
  constructor
  · intro h f u
    by_contra! t
    apply h
    refine ⟨f,u,fun x g => ?_⟩
    have p : discount f x := (strict_on_first _ _).mpr g
    exact t x ((exact_side _ _).mp p).1 p
  rintro h ⟨f,u,v⟩
  obtain ⟨x,_,p⟩ := h f u
  exact v x ((strict_on_first _ _).mp p)

end
end KnotRoundTrip.Next.Fourth
