import OwnCubePressSource
import FWCore

/-! What an alternative position says, and what a genuine substitution
    would need to do. Every prefix is priced against the original packet.
    No choice of a common code is made before the induction. -/
namespace FinalWeave.Substitute
open Complexity KnotRoundTrip.Next
open KnotRoundTrip.Next.Feedback.Native
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.OriginCut.Press
open PNP.Replay (Slot)
open Weave.OddCube (Corner)
open Pairs (Input)
open scoped Classical
noncomputable section
variable {p c : W} {n E : ℕ} {R : W → W}
    (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)

def alternate (R : W → W) (c : W) (i j : Corner) :=
  Related P (R (Complexity.pair p c)) f e false i j

theorem meaning (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (i j : Corner) (ne : i≠j) :
    alternate P f e R c i j ↔ ¬Crossing.Full p c := by
  rw [alternate,released P _ f e inj,or_iff_right ne,source_iff test valid]

theorem all_or_none (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (i : Corner) :
    (∃ j, j≠i ∧ alternate P f e R c i j) ↔
    ∀ j, j≠i → alternate P f e R c i j := by
  constructor
  · rintro ⟨j,ne,h⟩ k diff
    exact (meaning P f e test valid inj i k diff.symm).mpr
      ((meaning P f e test valid inj i j ne.symm).mp h)
  intro h
  obtain ⟨j,diff⟩ := exists_ne i
  exact ⟨j,diff,h j diff⟩

theorem short_iff (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (i j : Corner) (ne : i≠j) :
    p∈Shore.Q ↔ ∃ c : W, c.length≤p.length^3 ∧ ¬alternate P f e R c i j := by
  rw [Shore.original]
  constructor
  · rintro ⟨legal,c,len,ok⟩
    exact ⟨c,len,fun h => (meaning P f e test valid inj i j ne).mp h ⟨legal,ok⟩⟩
  rintro ⟨c,len,h⟩
  have full : Crossing.Full p c :=
    Classical.byContradiction (fun no => h ((meaning P f e test valid inj i j ne).mpr no))
  exact ⟨valid,c,len,full.2⟩

def covers (p : W) (rows : List W) := ∀ r : W, r∈rows ↔ r.length=Shore.width p
def good (p : W) (rows : List W) := ∃ c, agrees p c rows
def block (p : W) (rows : List W) :=
  ∃ (before : List W) (r : W) (tail : List W), rows=before++r::tail ∧
    good p before ∧ ¬good p (before++[r])

theorem empty (p : W) : good p [] :=
  ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem first_block (p : W) (pre rows : List W)
    (start : good p pre) (fail : ¬good p (pre++rows)) : block p (pre++rows) := by
  induction rows generalizing pre with
  | nil => simp only [List.append_nil] at fail; exact (fail start).elim
  | cons r rest ih =>
    by_cases next : good p (pre++[r])
    · have eq : (pre++[r])++rest=pre++r::rest := by simp
      rw [←eq] at fail ⊢
      exact ih _ next fail
    exact ⟨pre,r,rest,rfl,start,next⟩

theorem whole (valid : p∈Shore.dom) {rows : List W} (all : covers p rows) :
    p∈Shore.Q ↔ good p rows := by
  rw [Shore.original]
  exact ⟨fun ⟨_,c,l,h⟩ => ⟨c,l,fun r m => h r ((all r).mp m)⟩,
    fun ⟨c,l,h⟩ => ⟨valid,c,l,fun r m => h r ((all r).mpr m)⟩⟩

/-- The next answer may be a completely different code and may lose
    arbitrary later rows. Only the previously secured prefix is protected. -/
def advance (p : W) (rows : List W) :=
  ∀ (pre : List W) (r : W) (tail : List W), rows=pre++r::tail →
    ∀ c, agrees p c pre → ¬demand p c r → ∃ d, agrees p d pre ∧ demand p d r

theorem repair (valid : p∈Shore.dom) {rows : List W} (all : covers p rows) :
    advance p rows ↔ p∈Shore.Q := by
  rw [whole valid all]
  constructor
  · intro step
    by_contra no
    have fail := first_block p [] rows (empty p) (by simpa using no)
    obtain ⟨pre,r,tail,eq,⟨c,ok⟩,stop⟩ := fail
    have add (d : W) (old : agrees p d pre) (yes : demand p d r) : good p (pre++[r]) := by
      refine ⟨d,old.1,fun z h => ?_⟩
      rcases List.mem_append.mp h with past|last
      · exact old.2 _ past
      rw [List.mem_singleton.mp last]
      exact yes
    obtain ⟨d,h,k⟩ := step pre r tail eq c ok (fun hit => stop (add c ok hit))
    exact stop (add d h k)
  rintro ⟨d,len,h⟩ pre r tail eq _ _ _
  rw [eq] at h
  exact ⟨d,⟨len,fun _ m => h _ (List.mem_append.mpr (.inl m))⟩,
    h r (List.mem_append.mpr (.inr (List.mem_cons_self ..)))⟩

theorem negative (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (no : p∉Shore.Q) {rows : List W} (all : covers p rows) :
    (∀ c : W, c.length≤p.length^3 → ∀ i j, i≠j → alternate P f e R c i j) ∧
    block p rows ∧ ¬advance p rows := by
  refine ⟨fun c len i j ne => ?_,?_,mt (repair valid all).mp no⟩
  · by_contra missing
    exact no ((short_iff P f e test valid inj i j ne).mpr ⟨c,len,missing⟩)
  exact first_block p [] rows (empty p) (mt (whole valid all).mpr no)

end
end FinalWeave.Substitute
#print axioms FinalWeave.Substitute.meaning
#print axioms FinalWeave.Substitute.short_iff
#print axioms FinalWeave.Substitute.repair
#print axioms FinalWeave.Substitute.negative
