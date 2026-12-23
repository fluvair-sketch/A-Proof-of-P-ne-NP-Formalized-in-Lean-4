import AfterReceipt

/-! # A standard diagonal with an anomalous double lift

This construction keeps ALL separate unary tests, even noncomputable
ones. The two ordered pairs only disagree after a joint equality test.
One argument of this joint test is an external address after receipt.
Consequently the construction is an obstruction to replacing a joint
compactification by a product of marginals, not a separation proof.
-/
namespace TwoTopologies
open Filter Topology
open scoped Classical
noncomputable section

abbrev Spot := Σ n : ℕ, Fin n
abbrev Unary := Spot → Bool
abbrev Stage := Finset Unary × ℕ

/-- Equal width is literal. The two points cannot differ on any of the
listed unary questions, regardless of the work used to answer one. -/
theorem collide (s : Finset Unary) (N : ℕ) :
    ∃ i j : Spot, N < i.1 ∧ i.1=j.1 ∧ i≠j ∧ ∀ f ∈ s, f i = f j := by
  let C := (↥s → Bool)
  let n := Fintype.card C + N + 1
  let report : Fin n → C := fun i f => f.val ⟨n,i⟩
  have miss : ¬ Function.Injective report := by
    intro h
    have le := Fintype.card_le_of_injective report h
    rw [Fintype.card_fin] at le
    unfold n at le;omega
  unfold Function.Injective at miss
  push Not at miss
  obtain ⟨i,j,e,d⟩ := miss
  refine ⟨⟨n,i⟩,⟨n,j⟩,show N < n by unfold n;omega,rfl,?_,?_⟩
  · intro eq
    have h : i.val = j.val := congrArg (fun p : Spot => p.2.val) eq
    exact d (Fin.ext h)
  · intro f hf;exact congrFun e ⟨f,hf⟩

def side (x : Spot) (f : Unary) := f x
def evaluation (x y : Spot) := decide (x=y)

/-- A single common limit, with the address literally shared in each
finite pair. The two source marks are selected together. -/
theorem common : ∃ (U : Ultrafilter Stage) (x y : Stage → Spot) (z : Unary → Bool),
    (∀ s, (x s).1 = (y s).1 ∧ evaluation (x s) (x s)=true ∧ evaluation (y s) (x s)=false) ∧
    Tendsto (fun s => (x s).1) U atTop ∧
    Tendsto (fun s => side (x s)) U (𝓝 z) ∧ Tendsto (fun s => side (y s)) U (𝓝 z) := by
  choose x y large eq diff same using fun s : Stage => collide s.1 s.2
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter Stage)
  have fixed (f : Unary) : ∃ b : Bool, ∀ᶠ s in U, f (x s)=b := by
    apply (Ultrafilter.eventually_exists_iff (f:=U) (P:=fun b s => f (x s) = b)).mp
    exact Eventually.of_forall (fun s => ⟨_,rfl⟩)
  choose z hz using fixed
  refine ⟨U,x,y,z,fun s => ⟨eq s,decide_eq_true rfl,decide_eq_false (diff s).symm⟩,?_,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    exact ((eventually_ge_atTop ((∅,n) : Stage)).filter_mono le).mono
      fun s ge => ge.2.trans (large s).le
  · exact tendsto_pi_nhds.mpr fun f => tendsto_nhds_of_eventually_eq (hz f)
  · apply tendsto_pi_nhds.mpr
    intro f
    apply tendsto_nhds_of_eventually_eq
    have reach := (eventually_ge_atTop (({f},0) : Stage)).filter_mono le
    exact (reach.and (hz f)).mono fun s h => (same s f (h.1.1 (Finset.mem_singleton_self f))).symm.trans h.2

abbrev Marginals := (Unary → Bool) × (Unary → Bool)
def pairs (b : Bool) := {t : Marginals | ∃ x y : Spot,
   x.1=y.1 ∧ evaluation x y=b ∧ t=(side x,side y)}

theorem two_lifts : ∃ z, (z,z) ∈ closure (pairs true) ∩ closure (pairs false) := by
  obtain ⟨U,x,y,z,h,_,l,r⟩ := common
  refine ⟨z,mem_closure_of_tendsto (l.prodMk_nhds l) ?_,mem_closure_of_tendsto (r.prodMk_nhds l) ?_⟩
  · exact Eventually.of_forall (fun s => ⟨x s,x s,rfl,(h s).2.1,rfl⟩)
  · exact Eventually.of_forall (fun s => ⟨y s,x s,(h s).1.symm,(h s).2.2,rfl⟩)

/-- On the joint domain, the one fixed Boolean relation is already a
separator. The gap was caused by allowing two marginal reports to meet. -/
theorem no_product_reader : ¬ ∃ h : Marginals → Bool, Continuous h ∧
    ∀ x y, x.1=y.1 → h (side x,side y) = evaluation x y := by
  rintro ⟨h,cont,eq⟩
  obtain ⟨z,l,r⟩ := two_lifts
  have hit (b : Bool) (inC : (z,z) ∈ closure (pairs b)) : h (z,z)=b := by
    have closed : IsClosed {v | h v=b} := (isClosed_discrete ({b} : Set Bool)).preimage cont
    refine closure_minimal ?_ closed inC
    rintro _ ⟨x,y,same,a,rfl⟩;exact (eq _ _ same).trans a
  exact Bool.false_ne_true ((hit false r).symm.trans (hit true l))
end
end TwoTopologies
