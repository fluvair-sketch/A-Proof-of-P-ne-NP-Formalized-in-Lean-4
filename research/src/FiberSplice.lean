import FiberCapacity

/-! How many actual wires of the phase flip must be changed?
A single redirection can keep all live fibres but costs a collision.
A reversible repair is forced on two ports and is unique there at optimum. -/
namespace BarrierRoundTrip.Thread.Splice
open Complexity
open Stars (W vertex live)
open Shores (side span)
open Crossing (fromSide through)
open scoped Classical
noncomputable section

def edits (x : W) (R : W → W) := (ports x).filter fun a => R a ≠ flip a
def divert (h b a : W) := if a = flip h then b else flip a

theorem ports_at {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    h ∈ ports x ∧ flip h ∈ ports x :=
  ⟨allowed.mpr ((ok.2.1 _).mp u.1),allowed.mpr ((ok.2.1 _).mp (partner ok u).1)⟩

theorem must_change {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (R : W → W) (keep : carries y R) : flip h ∈ edits x R := by
  have yes := keep _ (partner ok u).2
  refine Finset.mem_filter.mpr ⟨(ports_at ok u).2,fun e => ?_⟩
  rw [e,twice] at yes
  exact u.2 yes

theorem other_slot {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    ∃ b, live y b ∧ side b=side h := by
  have size : 2 ≤ h.length := by rw [(ok.2.1 _).mp u.1,span];omega
  rcases h with _|⟨c,_|⟨d,p⟩⟩
  · contradiction
  · contradiction
  have val := (ok.2.1 (c::(!d)::p)).mpr ((ok.2.1 _).mp u.1)
  refine ⟨c::(!d)::p,Classical.byContradiction fun no => ?_,rfl⟩
  have e := (unique ok).unique ⟨val,no⟩ u
  cases d <;> simp at e

/-- Keep the side reversal and all live fibres, changing exactly one
wire. This is necessarily a merger of two genuinely live sources. -/
theorem one_wire {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    ∃ R : W → W, legal y R ∧ carries y R ∧ (∀ a, side (R a) = side (flip a)) ∧
      edits x R = {flip h} ∧
      ∃ c ∈ fromSide x h, c ≠ flip h ∧ live y c ∧ R c = R (flip h) ∧
        (∀ a d, a≠d → R a=R d → (a=c ∧ d=flip h) ∨ (a=flip h ∧ d=c)) := by
  obtain ⟨b,yes,s⟩ := other_slot ok u
  have ne : b ≠ h := fun e => u.2 (e ▸ yes)
  have inj : Function.Injective flip := Function.LeftInverse.injective twice
  have change : flip b ≠ flip h := fun e => ne (inj e)
  have p := allowed.mpr ((ok.2.1 _).mp (valid_live yes))
  have q : flip b ∈ fromSide x h := by
    refine Finset.mem_filter.mpr ⟨(through p).1,?_⟩
    rw [(through p).2,s];cases side h <;> decide
  refine ⟨divert h b,?_,?_,?_,?_,flip b,q,change,Crossing.source_live ok u q,?_,?_⟩
  · intro a
    by_cases eq : a=flip h
    · subst a
      rw [divert,ite_eq_left rfl]
      exact iff_of_true (valid_live yes) (partner ok u).1
    · rw [divert,ite_eq_right eq];exact preserves_vertices _ _
  · intro a ha
    by_cases eq : a=flip h
    · rw [divert,ite_eq_left eq];exact yes
    · rw [divert,ite_eq_right eq]
      exact Classical.byContradiction fun no => eq ((directed ok u _).1.mp ⟨ha,no⟩)
  · intro a;by_cases eq : a=flip h
    · subst a;rw [divert,ite_eq_left rfl,twice,s]
    · rw [divert,ite_eq_right eq]
  · ext a
    by_cases eq : a=flip h
    · subst a
      simp [edits,divert,twice,ne,(ports_at ok u).2]
    · simp [edits,divert,eq]
  · simp [divert,change,twice]
  · intro a d diff eq
    by_cases ac : a=flip h
    · have dc := fun t : d=flip h => diff (ac.trans t.symm)
      rw [divert,ite_eq_left ac,divert,ite_eq_right dc] at eq
      exact Or.inr ⟨ac,(twice d).symm.trans (congrArg flip eq.symm)⟩
    · by_cases dc : d=flip h
      · rw [divert,ite_eq_right ac,divert,ite_eq_left dc] at eq
        exact Or.inl ⟨(twice a).symm.trans (congrArg flip eq),dc⟩
      · rw [divert,ite_eq_right ac,divert,ite_eq_right dc] at eq
        exact (diff (inj eq)).elim

def mend (y a : W) := if gap y a then a else flip a
theorem symmetry (y a : W) : gap y (flip a) ↔ gap y a := by rw [gap,gap,twice,ne_comm]
theorem involutive (y : W) : Function.Involutive (mend y) := by
  intro a
  by_cases e : gap y a
  · simp [mend,e]
  · simp [mend,e,symmetry,twice]

def repair (y : W) : W ≃ W := ⟨mend y,mend y,involutive y,involutive y⟩
theorem fixed {x y h : W} (ok : Built x y) (u : Shores.hole y h) : repair y h=h :=
  ite_eq_left ((endpoints ok u _).mpr (Or.inl rfl))

theorem feasible {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    legal y (repair y) ∧ carries y (repair y) ∧ edits x (repair y) = {h,flip h} := by
  have valid : legal y (repair y) := by
    intro a
    change vertex y (mend y a) ↔ _
    rw [mend]
    split
    · exact Iff.rfl
    · exact preserves_vertices y a
  refine ⟨valid,(carries_iff ok u _ valid).mpr (fixed ok u),?_⟩
  ext a
  rw [edits,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,← endpoints ok u]
  change _ ∧ mend y a ≠ flip a ↔ _
  by_cases e : gap y a
  · have p : a ∈ ports x := by
      rcases (endpoints ok u a).mp e with rfl|rfl
      · exact (ports_at ok u).1
      · exact (ports_at ok u).2
    have diff : a ≠ flip a := Ne.symm (free (a:=a) (by rw [allowed.mp p,span];omega))
    simp [mend,e,p,diff]
  · simp [mend,e]

theorem mandatory {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (R : W ≃ W) (l : legal y R) (keep : carries y R) :
    {h,flip h} ⊆ edits x R := by
  have fix := (carries_iff ok u R l).mp keep
  have atH : h ∈ edits x R := Finset.mem_filter.mpr ⟨(ports_at ok u).1,
    fun e => free (pos ok u) (e.symm.trans fix)⟩
  exact Finset.insert_subset_iff.mpr ⟨atH,Finset.singleton_subset_iff.mpr (must_change ok u _ keep)⟩

theorem two {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    ({h,flip h} : Finset W).card = 2 := by simp [Ne.symm (free (pos ok u))]

theorem optimal {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (R : W ≃ W) (l : legal y R) (keep : carries y R) (limit : (edits x R).card ≤ 2) :
    edits x R = {h,flip h} ∧ ∀ a ∈ ports x, R a=repair y a := by
  have eq : edits x R = {h,flip h} :=
    (Finset.eq_of_subset_of_card_le (mandatory ok u R l keep) (by rw [two ok u];exact limit)).symm
  have fix := (carries_iff ok u R l).mp keep
  have rest (a : W) (p : a ∈ ports x) (ne : a≠h) (other : a≠flip h) : R a=flip a := by
    by_contra diff
    have m : a ∈ edits x R := Finset.mem_filter.mpr ⟨p,diff⟩
    simp [eq,ne,other] at m
  refine ⟨eq,fun a p => ?_⟩
  change R a=mend y a
  rw [mend,endpoints ok u]
  split
  · rename_i site
    rcases site with rfl|rfl
    · exact fix
    · have v := (l _).mpr (partner ok u).1
      have d : R (flip h) ≠ h := fun t => free (pos ok u) (R.injective (t.trans fix.symm))
      by_contra ne
      have notH : flip (R (flip h)) ≠ h := fun e => ne ((twice _).symm.trans (congrArg flip e))
      have notF : flip (R (flip h)) ≠ flip h := fun e =>
        d ((Function.LeftInverse.injective twice) e)
      have r := rest _ (through (allowed.mpr ((ok.2.1 _).mp v))).1 notH notF
      rw [twice] at r
      exact notF (R.injective r)
  · rename_i site
    exact rest _ p (fun e => site (Or.inl e)) (fun e => site (Or.inr e))
end
end BarrierRoundTrip.Thread.Splice
#print axioms BarrierRoundTrip.Thread.Splice.one_wire
#print axioms BarrierRoundTrip.Thread.Splice.mandatory
#print axioms BarrierRoundTrip.Thread.Splice.feasible
#print axioms BarrierRoundTrip.Thread.Splice.optimal
