import OriginRepair
import OriginDepth

/-! Exact relative distance, including arbitrary promise sets and arbitrary baseline circuits. A closed separator is an unpriced semantic set. Its existence says nothing yet about circuit size. -/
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

variable {C R : RawCircuit} {T : Set Bits} {D : Finset Bits} {b : ℕ}

def change (P : Packet) (C : RawCircuit) (X : Set Bits) :=
  (words (width P.w)).filter (fun z => ¬(z∈allowed C ↔ z∈X))
theorem changed : z∈change P C A ↔ z.length=width P.w ∧ ¬(z∈allowed C ↔ z∈A) := by
  rw [change,Finset.mem_filter,words_iff]
def avoids (X T : Set Bits) := ∀ z∈T, z∉X
def sep (P : Packet) (T X : Set Bits) := stable P X ∧ avoids X T
def band (P : Packet) (T L U : Set Bits) := H P U ⊆ L ∧ L⊆U ∧ avoids U T

theorem canonical_band (s : sep P T B) : band P T (H P B) B :=
  ⟨Set.Subset.rfl,s.1,s.2⟩
theorem distance_le (g : A⊆B) :
    errors P A B C≤(change P C B).card := by
  have h : missed P A C ∪ extra P B C ⊆ change P C B := by
    intro z a
    rcases Finset.mem_union.mp a with m|e
    · obtain ⟨u,zp,zn⟩ := missed_iff.mp m
      exact changed.mpr ⟨u,fun r => zn (r.mpr (g zp))⟩
    obtain ⟨v,d,f⟩ := extra_iff.mp e
    exact changed.mpr ⟨sized v,fun r => f (r.mp d)⟩
  unfold errors
  rw [←Finset.card_union_of_disjoint (disjoint_errors P A B C)]
  exact Finset.card_le_card h

def repair (P : Packet) (A B : Set Bits) (C : RawCircuit) : Set Bits :=
  {z | (z∈allowed C ∧ z∉extra P B C) ∨ z∈missed P A C}

theorem exact_changes :
    change P C (repair P A B C) = missed P A C ∪ extra P B C := by
  ext z
  rw [changed,Finset.mem_union,missed_iff,extra_iff]
  change _ ∧ ¬ (_ ↔ (_ ∧ z∉extra P B C) ∨ z∈missed P A C) ↔ _
  rw [missed_iff,extra_iff]
  have u := @sized P z
  tauto

theorem repair_dist :
    (change P C (repair P A B C)).card = errors P A B C := by
  rw [exact_changes,Finset.card_union_of_disjoint (disjoint_errors P A B C)]
  rfl
theorem repair_sep (ok : band P T A B) (v : ∀ z∈T, active P z) :
    sep P T (repair P A B C) := by
  have u (z : Bits) (w : active P z) (p : z∈repair P A B C) : z∈B := by
    rcases p with ⟨c,t⟩|m
    · exact Classical.byContradiction (fun g => t (extra_iff.mpr ⟨w,c,g⟩))
    exact ok.2.1 (missed_iff.mp m).2.1
  refine ⟨fun z h => ?_,fun z e r => ok.2.2 _ e (u _ (v _ e) r)⟩
  have g := ok.1 (uses u h)
  by_cases b : z∈allowed C
  · exact .inl ⟨b,fun k => (extra_iff.mp k).2.2 (ok.2.1 g)⟩
  exact .inr (missed_iff.mpr ⟨printed h,g,b⟩)

theorem near_iff (v : ∀ z∈T, active P z) :
    (∃ X, sep P T X ∧ (change P C X).card≤b) ↔
    (∃ L U, band P T L U ∧ errors P L U C≤b) := by
  refine ⟨fun ⟨_,s,d⟩ => ⟨_,_,canonical_band s,(distance_le s.1).trans d⟩,?_⟩
  rintro ⟨L,U,f,g⟩
  exact ⟨_,repair_sep f v,repair_dist.trans_le g⟩

def projectCut (P : Packet) (A T X : Set Bits) :=
  (cone P A T).filter (fun z => z∉X)
theorem restrict_sep (a : stable P A) (v : ∀ z∈T, active P z) (x : sep P T S) :
    cuts P A T (projectCut P A T S) := by
  have sub : remove A (projectCut P A T S)⊆A := fun _ k => k.1
  refine ⟨fun z p => member.mp (Finset.mem_filter.mp p).1,fun z f => ?_,fun z r e => ?_⟩
  · refine ⟨a (mono P sub f),fun g => ?_⟩
    obtain ⟨j,t⟩ := Finset.mem_filter.mp g
    obtain ⟨y,h,b,l⟩ := parent f (B:=S) (fun m => t (x.1 m))
    exact h.2 (Finset.mem_filter.mpr ⟨member.mpr (.parent (member.mp j)
      (grow sub l) h.1 (fun u => b (u _ x.1))),b⟩)
  have u := x.2 z r
  exact Finset.mem_filter.mpr ⟨member.mpr (.target r (v z r) e
    (fun b => u (b _ x.1))),u⟩

theorem within : projectCut P (allowed C) T B ⊆ change P C B := by
  intro z e
  obtain ⟨h,n⟩ := Finset.mem_filter.mp e
  have v := belongs (member.mp h)
  exact changed.mpr ⟨sized v.1,fun w => n (w.mp v.2.1)⟩
theorem cut_changes (p : cuts P (allowed C) T D) :
    change P C (remove (allowed C) D) = D := by
  ext z
  rw [changed]
  change _ ∧ ¬ (_ ↔ _ ∧ z∉D) ↔ _
  constructor
  · tauto
  intro u
  have e := belongs (p.1 z u)
  exact ⟨sized e.1,fun f => (f.mp e.2.1).2 u⟩

theorem cut_iff (a : candidate P C) (v : ∀ z∈T, active P z) :
    (∃ D, cuts P (allowed C) T D ∧ D.card≤b) ↔
    (∃ X, sep P T X ∧ (change P C X).card≤b) := by
  refine ⟨fun ⟨D,u,h⟩ => ⟨_,⟨u.2.1,fun z g e => e.2 (u.2.2 _ g e.1)⟩,
    (congrArg Finset.card (cut_changes u)).trans_le h⟩,?_⟩
  rintro ⟨X,p,h⟩
  exact ⟨_,restrict_sep (law a) v p,(Finset.card_le_card within).trans h⟩

theorem three_equal (a : candidate P C) (v : ∀ z∈T, active P z) :
    (∃ D, cuts P (allowed C) T D ∧ D.card≤b) ↔
    (∃ L U, band P T L U ∧ errors P L U C≤b) :=
  (cut_iff a v).trans (near_iff v)

end
end CoastlineQ.Own.Origin
