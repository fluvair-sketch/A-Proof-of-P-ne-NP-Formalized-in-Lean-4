import FeasibleLengths

/-! Length is not a loophole here. The postprocessor may use an
arbitrary table for each exact input length. The number of fixed
Boolean P tests it sees is finite and independent of that length.
This is not a claim about P/poly or adaptive polynomial advice. -/
namespace KnotRoundTrip.Next.Feasible
open Complexity Complexity.SAT BarrierRoundTrip Filter
open Stars (W)
open PNP.Observation (AgreeOn)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def report (B : Finset ↥P) (x : W) : (↥B) → Bool := fun T => decide (x∈T.val.val)
def per_length :=
  ∃ B : Finset ↥P, ∃ f : ℕ → (↥B → Bool) → Bool,
    ∀ x : W, JointObservation.supported x → (f x.length (report B x)=true ↔ x∈obstruction)

theorem report_eq {B : Finset ↥P} {x y : W} (h : AgreeOn B x y) :
    report B x=report B y := by
  funext T;exact decide_eq_decide.mpr (h T.val T.property)

theorem criterion : per_length ↔ P=NP := by
  constructor
  · rintro ⟨B,f,r⟩
    by_contra n
    obtain ⟨p,q,h,t,l,e⟩ := Pins.produce n B []
    have a := (r _ (admissible [] (Pins.word p))).mpr h
    change f (Pins.output [] p).length (report B (Pins.output [] p))=true at a
    rw [l,report_eq e] at a
    exact t ((r _ (admissible [] (Pins.word q))).mp a)
  intro e
  have h : obstruction∈P := e.symm ▸ Spot.Ordered.complete_problem.2.1.1
  let T : ↥P := ⟨_,h⟩
  exact ⟨{T},fun _ r => r ⟨T,Finset.mem_singleton_self _⟩,fun _ _ => decide_eq_true_iff⟩

abbrev Index := Finset ↥P × ℕ
def same_scale (p : Point) :=
  ∃ u v : Ultrafilter W, point u=p ∧ point v=p ∧
    obstruction∈u ∧ obstruction∉v ∧
    {x | JointObservation.supported x}∈u ∧ {x | JointObservation.supported x}∈v ∧
    ∀ C : Set ℕ, {x : W | x.length∈C}∈u ↔ {x : W | x.length∈C}∈v

theorem on_length (h : P≠NP) (a : Stream) :
    ∃ p, same_scale p ∧ ∀ j, p ⟨test j,test_P j⟩=a j := by
  have select (i : Index) := Pins.produce h i.1 (segment a i.2)
  choose l r plus minus sizes tied using select
  let x := fun i : Index => Pins.output (segment a i.2) (l i)
  let y := fun i : Index => Pins.output (segment a i.2) (r i)
  obtain ⟨U,g⟩ := Ultrafilter.exists_le (atTop : Filter Index)
  have e : point (U.map x)=point (U.map y) := by
    refine (equivalent _ _).mpr ?_
    intro T q
    let v : ↥P := ⟨T,q⟩
    change (∀ᶠ i in (U : Filter Index), x i∈T) ↔ (∀ᶠ i in (U : Filter Index), y i∈T)
    apply eventually_congr
    have ge := (eventually_ge_atTop (({v},0) : Index)).filter_mono g
    exact ge.mono fun i hi => tied i v (hi.1 (Finset.mem_singleton_self _))
  have sl (C : Set ℕ) : {w : W | w.length∈C}∈U.map x ↔ {w : W | w.length∈C}∈U.map y := by
    change (∀ᶠ i in (U : Filter Index), (x i).length∈C) ↔
      (∀ᶠ i in (U : Filter Index), (y i).length∈C)
    exact eventually_congr (Eventually.of_forall fun i =>
      Iff.of_eq (congrArg (·∈C) (sizes i)))
  have yes : obstruction∈U.map x := by
    change ∀ᶠ i in (U : Filter Index), x i∈obstruction
    exact Eventually.of_forall plus
  have no : obstructionᶜ∈U.map y := by
    change ∀ᶠ i in (U : Filter Index), y i∉obstruction
    exact Eventually.of_forall minus
  refine ⟨point (U.map x),
    ⟨_,_,rfl,e.symm,yes,Ultrafilter.compl_mem_iff_notMem.mp no,?_,?_,sl⟩,?_⟩
  · change ∀ᶠ i in (U : Filter Index), JointObservation.supported (x i)
    exact Eventually.of_forall fun _ => admissible _ _
  · change ∀ᶠ i in (U : Filter Index), JointObservation.supported (y i)
    exact Eventually.of_forall fun _ => admissible _ _
  intro j
  have k : test j∈U.map x ↔ a j=true := by
    change (∀ᶠ i in (U : Filter Index), x i∈test j) ↔ _
    have ge := (eventually_ge_atTop ((∅,j+1) : Index)).filter_mono g
    refine Iff.trans (b:=∀ᶠ _ in (U : Filter Index), a j=true) ?_ eventually_const
    exact eventually_congr (ge.mono (fun i t => encoded a (Pins.word _) t.2))
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans k)

theorem entire : (P≠NP ↔ Nonempty ({p // same_scale p} ≃ Stream)) := by
  constructor
  · intro h
    choose f m k using on_length h
    let g : Stream → {p // same_scale p} := fun a => ⟨f a,m a⟩
    have p : Function.Injective g := by
      intro a b e
      have eq : f a=f b := congrArg Subtype.val e
      funext i;rw [←k a i,←k b i,eq]
    let j : {p // same_scale p} → Bad obstruction := fun v =>
      ⟨v.val,by obtain ⟨u,r,l,t,a,b,_⟩ := v.property;exact ⟨u,r,l,t,a,b⟩⟩
    have inj : Function.Injective j := by
      intro x y e
      have t : x.val=y.val := congrArg (fun p : Bad obstruction => p.val) e
      exact Subtype.ext t
    obtain ⟨a⟩ := upper obstruction
    exact Function.Embedding.antisymm ((⟨j,inj⟩ : _ ↪ _).trans a) ⟨g,p⟩
  rintro ⟨e⟩ eq
  obtain ⟨u,v,t,l,p,h,_⟩ := (e.symm (fun _ => false)).property
  have r : obstruction∈P := eq.symm ▸ Spot.Ordered.complete_problem.2.1.1
  exact h (((equivalent u v).mp (t.trans l.symm) _ r).mp p)

end
end KnotRoundTrip.Next.Feasible
