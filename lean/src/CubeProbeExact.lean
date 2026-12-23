import OnlineExtension
import RawBound

/-! Exact queries for one all-passing table versus an indexed family
with pairwise disjoint nonempty failure sets. No unique binary name
is required. The simulator is the project's multiquadratic one. -/
namespace KnotRoundTrip.Next.Saturation.Read
open BarrierRoundTrip
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 2048
variable {I X : Type}

def all (t : X → Bool) := decide (∀ x, t x=true)
def domain (T : I → X → Bool) (t : X → Bool) := t=(fun _ => true) ∨ ∃ i, t=T i
structure DisjointFailures (T : I → X → Bool) : Prop where
  changed : ∀ i, ∃ x, T i x=false
  unique : ∀ i k x, T i x=false → T k x=false → i=k

variable {T : I → X → Bool}
theorem different (h : DisjointFailures T) (i : I) : all (T i)=false := by
  obtain ⟨x,e⟩ := h.changed i
  exact decide_eq_false (fun hit => Bool.false_ne_true (e.symm.trans (hit x)))

theorem lower (h : DisjointFailures T) (R : Raw.Tree X) (S : Finset I)
    (base : R.run (fun _ => true)=true)
    (hit : ∀ i∈S, R.run (T i)=false) : S.card≤R.depth := by
  induction R generalizing S with
  | leaf b =>
    have none : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i k =>
      Bool.false_ne_true ((hit i k).symm.trans base)
    rw [none];exact Nat.zero_le _
  | ask x next ih =>
    have small : (S.filter (fun i => ¬ T i x=true)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i u k v
      exact h.unique i k x (Bool.eq_false_iff.mpr (Finset.mem_filter.mp u).2)
        (Bool.eq_false_iff.mpr (Finset.mem_filter.mp v).2)
    have rest : (S.filter (fun i => T i x=true)).card≤(next true).depth := by
      apply ih true _ base
      intro i u
      obtain ⟨mem,t⟩ := Finset.mem_filter.mp u
      have k := hit i mem
      rwa [Raw.Tree.run,t] at k
    have total := Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i => T i x=true)
    have limit := Raw.Tree.next_le x next true
    omega

theorem upper (h : DisjointFailures T) (S : Finset I) :
    ∃ R : Raw.Tree X, R.depth≤S.card ∧ R.run (fun _ => true)=true ∧
      ∀ i∈S, R.run (T i)=false := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.leaf true,le_rfl,rfl,by simp⟩
  | @insert i S off ih =>
    obtain ⟨r,d,u,v⟩ := ih
    obtain ⟨x,b⟩ := h.changed i
    let next := fun a : Bool => if a=true then r else Raw.Tree.leaf false
    refine ⟨.ask x next,?_,u,fun k m => ?_⟩
    · rw [Raw.Tree.depth,Finset.card_insert_of_notMem off]
      simpa only [next,Bool.false_eq_true,ite_false,ite_true,Raw.Tree.depth,Nat.zero_max]
        using Nat.succ_le_succ d
    rw [Raw.Tree.run]
    cases a : T k x with
    | false => rfl
    | true =>
      have diff : k≠i := fun e => Bool.false_ne_true (b.symm.trans (e ▸ a))
      exact v k ((Finset.mem_insert.mp m).resolve_left diff)

theorem exact [Fintype I] (h : DisjointFailures T) (d : ℕ) :
    (∃ R : Raw.Tree X, R.depth≤d ∧ ∀ t, domain T t → R.run t=all t) ↔
      Fintype.card I≤d := by
  constructor
  · rintro ⟨R,k,e⟩
    have yes : R.run (fun _ => true)=true := (e _ (.inl rfl)).trans (decide_eq_true (fun _ => rfl))
    have no (i : I) : R.run (T i)=false := (e _ (.inr ⟨i,rfl⟩)).trans (different h i)
    exact (Finset.card_univ (α:=I)).symm.trans_le
      ((lower h R Finset.univ yes (fun i _ => no i)).trans k)
  intro cost
  obtain ⟨R,a,b,c⟩ := upper h Finset.univ
  refine ⟨R,a.trans (Finset.card_univ.trans_le cost),fun t g => ?_⟩
  rcases g with rfl|⟨i,rfl⟩
  · exact b.trans (decide_eq_true (fun _ => rfl)).symm
  exact (c i (Finset.mem_univ _)).trans (different h i).symm

theorem fields [Fintype I] [Fintype X] {T : I → (X → Bool) → Bool}
    (h : DisjointFailures T) {ι : Type*} {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] (i : ι) (d : ℕ) :
    (∃ R : ExtensionBound.Tree K X, R.depth≤d ∧
      ∀ t P, domain T t → OnlineExtension.Extends t P → R.run P=all t) ↔
        Fintype.card I≤d :=
  (OnlineExtension.no_gain i _ _ _).trans (exact h d)

end
end KnotRoundTrip.Next.Saturation.Read
