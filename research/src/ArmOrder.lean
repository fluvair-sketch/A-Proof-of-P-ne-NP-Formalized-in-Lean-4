import TwinOnly
import NLabels

/-! Many possible arms on the very same set of addresses. These
are not abstract labels: candidate incidence on the actual 3-CNFs
is exactly the inclusion order on a Boolean lattice. -/
namespace KnotRoundTrip.Next.Arms
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Built best candidate)
open Fan (Block)
open scoped Classical
noncomputable section
variable {n : ℕ}

def rule (v : Block n) : Fan.Rule n := ⟨v,id,fun _ => .inl rfl⟩
def panel (v : Block n) := Fan.panel (rule v)
def support (v : Block n) := Finset.univ.filter fun j => v j=true
def below (u v : Block n) := support u⊆support v
def levels (v : Block n) := (support v).card

theorem enter (u v : Block n) :
    (rule v).fits u ↔ below u v := by
  constructor
  · intro h i m
    have on' := (Finset.mem_filter.mp m).2
    have p : u i=v i ∨ u i=false := h i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(p.resolve_right
      (fun k => Bool.false_ne_true (k.symm.trans on'))).symm.trans on'⟩
  intro s j
  change u j=v j ∨ u j=false
  cases e : u j
  · exact .inr rfl
  exact .inl (Finset.mem_filter.mp (s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))).2.symm

theorem primary (v : Block n) : best (panel v) (Fan.code v) := Fan.highest (rule v)

theorem payload (u : Block n) : Shores.payload (Fan.code u)=Fan.assignment u := by
  rw [Fan.code,Fan.column,Shape.decoded];rfl
theorem on (u : Block n) : Assignment.get (Fan.assignment u) 0=true :=
  (Fan.read_fill (Fan.aug u) (Fan.rest n) 0).trans (by simp [Fan.aug])
theorem ordered (u v : Block n) : candidate (panel v) (Fan.code u) ↔ below u v := by
  rw [←enter]
  refine ⟨?_,fun h => (Fan.syntax_col _ _ h).1⟩
  intro c
  have ne : Fan.code u≠Shores.repeated (panel v) false := by
    intro e;have h : Shores.side (Fan.code u)=true := rfl
    rw [e,Shores.repeated_side] at h;contradiction
  have t := (c.2.resolve_left ne).2
  rw [Thread.verifies,payload] at t
  obtain ⟨⟨φ,e,_,ok⟩,_⟩ := t
  have eq := CNF.encode_injective ((Fan.fixed (rule v)).symm.trans e)
  subst φ
  have raw := CNF.evalTotal_to3Aux_sound_internal (Assignment.get (Fan.assignment u))
    (Fan.beginAt n) (Guard.guarded (Fan.formula (rule v))) ok
  rw [Guard.semantics,on] at raw
  have s := ((Fan.truth (rule v) _).mp raw).2
  rw [Fan.reads] at s;exact s

theorem positive (v : Block n) : ThreeSAT.Witness (panel v) [] := Guard.empty _
theorem port (u v : Block n) : Fan.code u∈Thread.ports (panel v) := by
  apply Thread.allowed.mpr
  have e := (primary u).1.1
  rw [e,panel,panel,Shores.span,Shores.span,Fan.long,Fan.long]

theorem same_rank {u v : Block n} (h : below u v) (r : levels u=levels v) : u=v := by
  have e := Finset.eq_of_subset_of_card_le h (show (support v).card≤(support u).card from r.ge)
  funext i
  apply Bool.eq_iff_iff.mpr
  have p : i∈support u ↔ i∈support v := by rw [e]
  simpa [support] using p

def line (n : ℕ) (k : Fin (n+1)) : Block n := fun i => decide (i.val<k.val)
theorem chain {i j : Fin (n+1)} : below (line n i) (line n j) ↔ i≤j := by
  simp only [below,Finset.subset_iff,support,Finset.mem_filter,Finset.mem_univ,true_and,
    line,decide_eq_true_eq]
  constructor
  · intro h
    by_contra! lt
    have b := @h ⟨j.val,by omega⟩ lt
    exact lt_irrefl _ b
  intro h _ e;exact e.trans_le h

theorem along (n : ℕ) : Function.Injective (line n) := by
  intro i j h
  exact le_antisymm (chain.mp (by rw [h];exact Finset.Subset.refl _))
    (chain.mp (by rw [h];exact Finset.Subset.refl _))

end
end KnotRoundTrip.Next.Arms
