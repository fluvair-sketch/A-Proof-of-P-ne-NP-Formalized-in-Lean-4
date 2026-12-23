import OriginDistance

/-! Every deletion in an inclusion-minimal certificate is indispensable on its own. Apart from a target it alone can reactivate a genuine row pointing one tick towards a target. No pairing of independent hypothetical transcripts is used. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {D : Finset Bits} {T : Set Bits} {y : Bits} {C : RawCircuit}

def irred (P : Packet) (A T : Set Bits) (D : Finset Bits) :=
  cuts P A T D ∧ ∀ E, E ⊆ D → cuts P A T E → D ⊆ E
theorem economical (u : cuts P A T D) (v : ∀ E, cuts P A T E → D.card≤E.card) :
    irred P A T D :=
  ⟨u,fun E sub w => (Finset.eq_of_subset_of_card_le sub (v E w)).symm.subset⟩

theorem nearest (a : candidate P C) (v : ∀ z∈T, active P z)
    (p : sep P T S)
    (o : ∀ X, sep P T X → (change P C S).card≤(change P C X).card) :
    change P C S = projectCut P (allowed C) T S ∧
    irred P (allowed C) T (change P C S) := by
  have g := restrict_sep (law a) v p
  have b (E : Finset Bits) (u : cuts P (allowed C) T E) :
      (change P C S).card≤E.card := by
    rw [←cut_changes u]
    exact o _ ⟨u.2.1,fun z d e => e.2 (u.2.2 _ d e.1)⟩
  have eq := (Finset.eq_of_subset_of_card_le within (b _ g)).symm
  exact ⟨eq,economical (eq.symm ▸ g) b⟩

/-- Reinstate just y, holding every other deletion fixed. -/
def liftOne (A : Set Bits) (D : Finset Bits) (y : Bits) := insert y (remove A D)
def pivot (P : Packet) (A : Set Bits) (D : Finset Bits) (y z : Bits) :=
  y∈D ∧ z∈D ∧ link P (liftOne A D y) z y

theorem restore (a : y∈A) : liftOne A D y = remove A (D.erase y) := by
  ext z
  simp only [liftOne,Set.mem_insert_iff,remove,Set.mem_ofPred_eq,Finset.mem_erase]
  by_cases h : z=y
  · subst z; simp [a]
  tauto

theorem necessary (p : irred P A T D) (e : y∈D) (r : y∉T) :
    ¬stable P (liftOne A D y) := by
  intro w
  rw [restore (D:=D) (belongs (p.1.1 y e)).2.1] at w
  apply Finset.notMem_erase _ _ (p.2 (D.erase y) (Finset.erase_subset _ _) ?_ e)
  refine ⟨fun z t => p.1.1 z (Finset.mem_of_mem_erase t),w,fun z h a => ?_⟩
  exact Finset.mem_erase.mpr ⟨fun d => r (d ▸ h),p.1.2.2 z h a⟩

theorem next_tick (st : stable P A) (p : irred P A T D) (e : y∈D) (r : y∉T) :
    ∃ z, pivot P A D y z := by
  have no := necessary p e r
  have sub : liftOne A D y ⊆ A := by
    intro z f
    rcases Set.mem_insert_iff.mp f with d|v
    · rw [d];exact (belongs (p.1.1 y e)).2.1
    exact v.1
  have fail : ∃ z∈H P (liftOne A D y), z∉liftOne A D y := by
    by_contra! all
    exact no (fun z => all z)
  obtain ⟨z,t,m⟩ := fail
  have ok := st (mono P sub t)
  have drop : z∈D := Classical.byContradiction (fun n =>
    m (Set.mem_insert_of_mem _ (show z∈remove A D from ⟨ok,n⟩)))
  obtain ⟨q,o,w,k⟩ := parent (B:=remove A D) t
    (fun h => (p.1.2.1 h).2 drop)
  have hit := (Set.mem_insert_iff.mp o).resolve_right w
  subst q
  exact ⟨z,e,drop,k⟩

theorem pivot_time (d : bounded P) (p : pivot P A D y z) :
    degree P y+1=degree P z := one_earlier d p.2.2

theorem all_other (p : pivot P A D y z) :
    z∈H P (liftOne A D y) := by
  obtain ⟨_,_,r,t,m,a,v,f,u,g,l,h,_,eq,_⟩ := p
  rw [eq]
  exact Forced.step r t m a v u g l h

theorem height (d : bounded P) (p : cuts P A {z} D) (e : y∈D) :
    degree P y≤degree P z := by
  have q := p.1 y e
  clear e
  induction q with
  | target r _ _ _ =>
    rw [Set.mem_singleton_iff.mp r]
  | parent _ edge _ _ ih =>
    have v := one_earlier d edge
    omega

end
end CoastlineQ.Own.Origin
