import ReportCut

/-! # The certificate can be local to a real board

A single report group may be shared by different corner pairs each time.
The theorem requires the class balance for every decoder on the JOINT
report. An unbounded supply is explicitly a premise, never an axiom.
-/
namespace JointRenewal
open LivePairs CheckedMenu FullExterior MeetResidual OriginalReturn ReportCut
open scoped Classical
noncomputable section

def balanced {I : Type} (f : Query → I) (p q r s : Deck) :=
  ∀ d : I → Int, contrast (d ∘ f) p + contrast (d ∘ f) r =
    contrast (d ∘ f) q + contrast (d ∘ f) s

theorem replace {D : Set Query} {p : Deck} (inside : ∀ i, p i ∈ D)
    {f g : Query → Int} (sameOn : ∀ a ∈ D, f a=g a) : contrast f p = contrast g p := by
  have e (i) := sameOn _ (inside i)
  unfold contrast;simp_rw [e]

theorem within {I : Type} {D : Set Query} {f : Query → I} {p q r s : Deck}
    (inD : ∀ i, p i ∈ D ∧ q i ∈ D ∧ r i ∈ D ∧ s i ∈ D)
    (P : carries p false) (Q : carries q false) (R : carries r false) (S : carries s true)
    (bal : balanced f p q r s) :
    ∃ a ∈ D, ∃ b ∈ D, yes a ∧ ¬yes b ∧ f a=f b := by
  by_contra none
  let d := fun i : I => bit (decide (∃ a ∈ D, yes a ∧ f a=i))
  have equal (v) (hv : v ∈ D) : truth v = (d ∘ f) v := by
    have h : yes v ↔ ∃ a ∈ D, yes a ∧ f a=f v := by
      constructor
      · exact fun e => ⟨v,hv,e,rfl⟩
      · rintro ⟨a,ha,y,eq⟩;by_contra no;exact none ⟨a,ha,v,hv,y,no,eq⟩
    exact congrArg bit (decide_eq_decide.mpr h)
  have eq := bal d
  rw [← replace (fun i => (inD i).1) equal,← replace (fun i => (inD i).2.1) equal,
    ← replace (fun i => (inD i).2.2.1) equal,← replace (fun i => (inD i).2.2.2) equal,
    value P,value Q,value R,value S] at eq
  exact (by decide : ¬ ((1:Int)-bit false + (1-bit false) = (1-bit false) + (1-bit true))) eq

def certificate (k : Nat) := ∃ p q r s, carries p false ∧ carries q false ∧
    carries r false ∧ carries s true ∧ balanced (view k) p q r s

theorem sufficient (supply : ∀ b : Nat, ∃ k ≥ b, certificate k) :
    ∃ u v, opposed u v := by
  apply DefectStream.opposite.mp
  apply LivePairs.sparse.mpr
  intro b
  obtain ⟨k,le,p,q,r,s,P,Q,R,S,bal⟩ := supply b
  obtain ⟨a,c,l,n,e⟩ := ReportCut.extract (view k) p q r s P Q R S bal
  exact ⟨k,le,(a,c),⟨l,n⟩,e⟩

/-- No joint-state recurrence or unique candidate is assumed. -/
theorem to_loom (supply : ∀ b : Nat, ∃ k ≥ b, certificate k) :
    ∃ x, ∀ n : Nat, OrbitMachine.valid (OrbitMachine.step^[n] x) := by
  obtain ⟨u,v,s⟩ := sufficient supply
  obtain ⟨h,base⟩ := FixedSheet.lift s.2.1
  exact ⟨(h,v),fun n => (OrbitMachine.invariant s base n).1⟩
end
end JointRenewal
#check JointRenewal.within
#check JointRenewal.sufficient
#check JointRenewal.to_loom
#print axioms JointRenewal.within
#print axioms JointRenewal.sufficient
#print axioms JointRenewal.to_loom
