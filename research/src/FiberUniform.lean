import FiberSplice

/-! A compiler may be given x as well as the queried port. It need not
list its edits, nor compute an inverse. However, achieving either sharp
minimum uniformly on this explicit family is equivalent to P=NP. -/
namespace BarrierRoundTrip.Thread.Splice
open Complexity
open Stars (W live vertex)
open Shores (side span)
open scoped Classical
noncomputable section

def Quick (R : W → W → W) :=
  (fun z => R (pairFst z) (pairSnd z)) ∈ FP
def oneTurn (g : W → W) :=
  ∃ R, Quick R ∧ ∀ x, legal (g x) (R x) ∧ carries (g x) (R x) ∧
    (∀ a, side (R x a)=side (flip a)) ∧ (edits x (R x)).card ≤ 1
def twoWay (g : W → W) :=
  ∃ R : W → (W ≃ W), Quick (fun x => R x) ∧
    ∀ x, legal (g x) (R x) ∧ carries (g x) (R x) ∧ (edits x (R x)).card ≤ 2

theorem from_changes {g : W → W} (ok : ∀ x, Built x (g x))
    {R : W → W → W} (quick : Quick R) (pass : ∀ x, carries (g x) (R x))
    (few : ∀ x, ∀ a ∈ edits x (R x), gap (g x) a) : P = NP := by
  let d := fun x a => decide (R x a ≠ flip a)
  have fast : Public d := (Board.eq_fp quick (mem_FP_comp pairSnd_mem_FP public_flip)).not.of_iff
    fun _ => decide_eq_true_iff.symm
  refine force ok (show 2<4 by decide) ⟨d,fast,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨h,u,_⟩ := unique (ok x)
    have diff := Finset.mem_filter.mp (must_change (ok x) u _ (pass x))
    exact ⟨_,diff.1,decide_eq_true diff.2⟩
  · apply le_of_eq
    exact (minimum_iff (ok x) _).mpr fun a p hit =>
      few x a (Finset.mem_filter.mpr ⟨p,of_decide_eq_true hit⟩)

def secondBit (a : W) := a.take 1 ++ flip (a.drop 1)
theorem second_fp : secondBit ∈ FP :=
  Cobham.appendFn_mem_FP (take_mem_FP id_mem_FP (UnaryFn.const 1))
    (mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 1)) public_flip)

theorem second_slot {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    live y (secondBit h) ∧ side (secondBit h)=side h := by
  have size : 2 ≤ h.length := by rw [(ok.2.1 _).mp u.1,span];omega
  rcases h with _|⟨c,_|⟨d,p⟩⟩
  · contradiction
  · contradiction
  have val := (ok.2.1 (c::(!d)::p)).mpr ((ok.2.1 _).mp u.1)
  refine ⟨Classical.byContradiction fun no => ?_,rfl⟩
  have e := (unique ok).unique ⟨val,no⟩ u
  cases d <;> simp at e

theorem one_iff {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Built x (g x)) :
    oneTurn g ↔ P = NP := by
  constructor
  · rintro ⟨R,quick,each⟩
    apply from_changes ok quick (fun x => (each x).2.1)
    intro x a p
    obtain ⟨h,u,_⟩ := unique (ok x)
    have sub : {flip h} ⊆ edits x (R x) :=
      Finset.singleton_subset_iff.mpr (must_change (ok x) u _ (each x).2.1)
    have q := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_singleton];exact (each x).2.2.2)
    rw [← q,Finset.mem_singleton] at p
    exact (endpoints (ok x) u _).mpr (Or.inr p)
  · intro eq
    obtain ⟨f,ff,sel⟩ := Stars.find_of_eq eq
    let H := f ∘ g
    have read := mem_FP_comp pairFst_mem_FP (mem_FP_comp fp ff)
    have route : Quick (fun x => divert (H x) (secondBit (H x))) :=
      (Board.eq_fp pairSnd_mem_FP (mem_FP_comp read public_flip)).ite_mem_FP
        (mem_FP_comp read second_fp) (mem_FP_comp pairSnd_mem_FP public_flip)
    refine ⟨_,route,fun x => ?_⟩
    have u : Shores.hole (g x) (H x) := sel _ (original_domain (ok x)).1.2.1
    obtain ⟨yes,s⟩ := second_slot (ok x) u
    refine ⟨?_,?_,?_,?_⟩
    · intro a
      by_cases e : a=flip (H x)
      · subst a
        rw [divert,ite_eq_left rfl]
        exact iff_of_true (valid_live yes) (partner (ok x) u).1
      · rw [divert,ite_eq_right e];exact preserves_vertices _ _
    · intro a liveA
      by_cases e : a=flip (H x)
      · rw [divert,ite_eq_left e];exact yes
      · rw [divert,ite_eq_right e]
        exact Classical.byContradiction fun no => e ((directed (ok x) u _).1.mp ⟨liveA,no⟩)
    · intro a
      by_cases e : a=flip (H x)
      · subst a;rw [divert,ite_eq_left rfl,twice,s]
      · rw [divert,ite_eq_right e]
    · apply Finset.card_le_one.mpr
      have only (a : W) (p : a ∈ edits x (divert (H x) (secondBit (H x)))) : a=flip (H x) := by
        by_contra ne
        exact (Finset.mem_filter.mp p).2 (ite_eq_right ne)
      intro a ha b hb;exact (only a ha).trans (only b hb).symm

theorem two_iff {g : W → W} (ok : ∀ x, Built x (g x)) :
    twoWay g ↔ P = NP := by
  constructor
  · rintro ⟨R,quick,each⟩
    apply from_changes ok quick (fun x => (each x).2.1)
    intro x a p
    obtain ⟨h,u,_⟩ := unique (ok x)
    obtain ⟨l,pass,lim⟩ := each x
    have eq := (optimal (ok x) u (R x) l pass lim).1
    change a ∈ edits x (R x) at p
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at p
    exact (endpoints (ok x) u _).mpr p
  · intro eq
    have low := P_compl (show (gapLang g)ᶜ ∈ P from
      eq.symm ▸ mem_complClass.mp (upper ok))
    rw [compl_compl] at low
    have read : FPPred (fun z => gap (g (pairFst z)) (pairSnd z)) :=
      exists_decisionFn_of_mem_P low
    have quick : Quick (fun x => repair (g x)) :=
      read.ite_mem_FP pairSnd_mem_FP (mem_FP_comp pairSnd_mem_FP public_flip)
    refine ⟨fun x => repair (g x),quick,fun x => ?_⟩
    obtain ⟨h,u,_⟩ := unique (ok x)
    obtain ⟨l,pass,c⟩ := feasible (ok x) u
    exact ⟨l,pass,(c ▸ (two (ok x) u).le : (edits x (repair (g x))).card ≤ 2)⟩

/-- One can still protect every actual witness fibre by undoing the
twist on an overestimate of the endpoint pair, with no SAT oracle. -/
def reserve (x a : W) := candidate x a ∨ candidate x (flip a)
def guardPort (x a : W) := if reserve x a then a else flip a

theorem guard_inv (x : W) : Function.Involutive (guardPort x) := by
  intro a
  have eq : reserve x (flip a) ↔ reserve x a := by rw [reserve,reserve,twice,or_comm]
  by_cases h : reserve x a
  · simp [guardPort,h]
  · simp [guardPort,h,eq,twice]

def guardMap (x : W) : W ≃ W := ⟨guardPort x,guardPort x,guard_inv x,guard_inv x⟩
theorem guard_fast : Quick (fun x => guardMap x) := by
  have test : FPPred (fun z => reserve (pairFst z) (pairSnd z)) :=
    (candidate_fp pairFst_mem_FP pairSnd_mem_FP).or
      (candidate_fp pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP public_flip))
  exact test.ite_mem_FP pairSnd_mem_FP (mem_FP_comp pairSnd_mem_FP public_flip)

theorem guard_ok {x y : W} (b : Built x y) :
    legal y (guardMap x) ∧ carries y (guardMap x) ∧
      (∀ a ∈ ports x, a ∈ edits x (guardMap x) ↔ reserve x a) := by
  have l : legal y (guardMap x) := by
    intro a
    change vertex y (guardPort x a) ↔ _
    rw [guardPort]
    split
    · exact Iff.rfl
    · exact preserves_vertices y a
  obtain ⟨h,u,_⟩ := unique b
  have r : reserve x h := Or.inl ((missing b h).mp u).1
  refine ⟨l,(carries_iff b u _ l).mpr (show guardPort x h=h from ite_eq_left r),fun a p => ?_⟩
  rw [edits,Finset.mem_filter,and_iff_right p]
  change guardPort x a ≠ flip a ↔ _
  have diff : a ≠ flip a := Ne.symm (free (a:=a) (by rw [allowed.mp p,span];omega))
  by_cases t : reserve x a <;> simp [guardPort,t,diff]
end
end BarrierRoundTrip.Thread.Splice
#print axioms BarrierRoundTrip.Thread.Splice.one_iff
#print axioms BarrierRoundTrip.Thread.Splice.two_iff
#print axioms BarrierRoundTrip.Thread.Splice.guard_fast
#print axioms BarrierRoundTrip.Thread.Splice.guard_ok
