import SourceAdvice

/-! The finite collision is on one and the same original 3-CNF.
All of the observer bits may be interpreted by an arbitrary function
of that source. The finite observation set is fixed beforehand. -/
namespace KnotRoundTrip.Next.Feasible.Source
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.Observation (AgreeOn)
open Spot.Ordered (obstruction shrinks)
open Reserve (node width)
open scoped Classical
noncomputable section

def constantIn (B : Finset ↥watches) (S : Set Query) :=
  ∀ x p r, (x,p)∈S → (x,r)∈S → AgreeOn B (x,p) (x,r) →
    (asks x p ↔ asks x r)

theorem synthesize (B : Finset ↥watches) (S : Set Query) (h : constantIn B S) :
    ∃ D∈watches, ∀ x p, (x,p)∈S → ((x,p)∈D ↔ asks x p) := by
  induction B using Finset.induction_on generalizing S with
  | empty =>
    let U : Language := {x | ∃ p, (x,p)∈S ∧ asks x p}
    refine ⟨_,source U,fun x p m => ?_⟩
    exact ⟨fun ⟨r,n,t⟩ => (h x r p n m (by simp [AgreeOn])).mp t,
      fun t => ⟨p,m,t⟩⟩
  | insert j B _ ih =>
    have branch (V : Set Query)
        (same : ∀ t u, t∈V → u∈V → (t∈j.val ↔ u∈j.val)) :
        constantIn B (S∩V) := by
      intro x p r m n t
      apply h x p r m.1 n.1
      intro q l
      rcases Finset.mem_insert.mp l with rfl|l
      · exact same _ _ m.2 n.2
      exact t _ l
    obtain ⟨A,a,r⟩ := ih (S∩j.val)
      (branch _ (fun _ _ u v => iff_of_true u v))
    obtain ⟨D,d,t⟩ := ih (S∩j.valᶜ)
      (branch _ (fun _ _ u v => iff_of_false u v))
    have cover := combine (closed.inter_mem j.property a)
      (closed.inter_mem (closed.compl_mem j.property) d)
    refine ⟨_,cover,fun x p u => ?_⟩
    by_cases v : (x,p)∈j.val
    · simpa [v] using r x p ⟨u,v⟩
    simpa [v] using t x p ⟨u,v⟩

def pair (B : Finset ↥watches) (x p r : W) :=
  forced x p ∧ forced x r ∧ asks x p ∧ ¬asks x r ∧ AgreeOn B (x,p) (x,r)

theorem joint (sep : P≠NP) (B : Finset ↥watches) (m : ℕ) :
    ∃ x∈ThreeSAT.language, m≤x.length ∧ ∃ p r, pair B x p r := by
  by_contra none
  let S : Set Query := {t | t.1∈ThreeSAT.language ∧ m≤t.1.length ∧ forced t.1 t.2}
  have same : constantIn B S := by
    intro x p r l u t
    have a : x∈ThreeSAT.language := l.1
    have v : m≤x.length := l.2.1
    constructor
    · intro y;by_contra n
      exact none ⟨x,a,v,p,r,l.2.2,u.2.2,y,n,t⟩
    intro y;by_contra n
    exact none ⟨x,a,v,r,p,u.2.2,l.2.2,y,n,fun d s => (t d s).symm⟩
  obtain ⟨D,t,a⟩ := synthesize B S same
  obtain ⟨x,u,l,p,r,n⟩ := required sep m t
  exact n (a x p ⟨u,l,r⟩)

theorem status {B : Finset ↥watches} {x p r : W} (h : pair B x p r) :
    let a := node x p
    let b := node x r
    a.length=b.length ∧
    JointObservation.supported a ∧ JointObservation.supported b ∧
    ¬shrinks false a ∧ shrinks false b ∧ shrinks true a ∧ shrinks true b ∧
    PNP.PrefixLanguage.Live x (p++[true]) ∧ ¬PNP.PrefixLanguage.Live x (p++[false]) ∧
    PNP.PrefixLanguage.Live x (r++[false]) ∧ ¬PNP.PrefixLanguage.Live x (r++[true]) := by
  obtain ⟨⟨v,l,a,s⟩,⟨u,m,b,t⟩,yes,no,_⟩ := h
  have g := (Reserve.activation v l true).mp yes
  have n := mt (Reserve.activation u m true).mpr no
  have f : ¬PNP.PrefixLanguage.Live x (p++[false]) := by
    cases a
    · exact s
    exact (s g).elim
  exact ⟨(Reserve.length x _).trans (Reserve.length x _).symm,
    Reserve.legal _ _,Reserve.legal _ _,yes,not_not.mp no,(Spot.Ordered.deformation _).2,
    (Spot.Ordered.deformation _).2,g,f,(Reserve.forced_step u m n _).mpr Bool.false_ne_true,n⟩

theorem criterion :
    (∀ B : Finset ↥watches, ∀ m : ℕ,
      ∃ x∈ThreeSAT.language, m≤x.length ∧ ∃ p r, pair B x p r) ↔ P≠NP := by
  refine ⟨fun u e => ?_,joint⟩
  let T : ↥watches := ⟨target,logical.1.mpr e⟩
  obtain ⟨x,_,_,p,r,_,_,a,b,h⟩ := u {T} 0
  exact b ((h T (Finset.mem_singleton_self _)).mp a)

end
end KnotRoundTrip.Next.Feasible.Source
