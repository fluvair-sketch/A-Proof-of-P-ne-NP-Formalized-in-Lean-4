import ReverseSignature
import SwitchCNF
import OwnReader

/-!
# Is a specific gate removable? Test membership in the solver's own image.

The switched formula is always satisfiable. Its witness bit one is a fallback;
witness bit zero describes a genuine counterexample. There is no extra input
wire to the network being analyzed. The same given reader selects both records.
-/
namespace SolverImage
open GateSelf
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness)

/-- A right-side witness is selected from the root iff it survives the fold. -/
theorem root_pick {r : Reader} (hr : Correct r) {x w : Word}
    (right : Back x w [true]) : pick r x [] = w ↔ w ∈ image x 0 := by
  have parent : Live x [] := ⟨w,right.full.1,w,rfl⟩
  constructor
  · intro eq
    exact ⟨[],rfl,(back_iff hr x w []).mpr ⟨parent,eq⟩⟩
  · rintro ⟨p,e,h⟩
    obtain rfl := List.eq_nil_of_length_eq_zero e
    exact ((back_iff hr x w []).mp h).2

/-- The survival of a selected record, not the existence of a solution,
answers the full bypass question. -/
theorem gate {n o k : ℕ} (s : Site n o k) (V : Net 1 (n+o)) (a : Wire k) :
    ∃ x w : Word, Witness x w ∧ Back x w [true] ∧ w ∈ image x 1 ∧
      (w ∈ image x 0 ↔ Net.Solves (Site.verified V) (s.bypass a)) ∧
      (w ∉ image x 0 ↔ ∃ v, s.Fails (Site.verified V) a v) ∧
      ∀ r : Reader, Correct r → pick r x [true] = w ∧
        (pick r x [] = w ↔ Net.Solves (Site.verified V) (s.bypass a)) := by
  obtain ⟨x,right,left⟩ := bypass_board s V a
  obtain ⟨w,back⟩ := has_back right
  have stay : w ∈ image x 0 ↔ ¬ Live x [false] := survives (p:=[]) back
  have ok : w ∈ image x 0 ↔ Net.Solves (Site.verified V) (s.bypass a) := by
    rw [stay,left]
    constructor
    · intro none v y good
      exact Classical.byContradiction fun bad => none ⟨v,y,good,bad⟩
    · rintro all ⟨v,y,h,bad⟩
      exact bad (all v y h)
  have gone : w ∉ image x 0 ↔ ∃ v, s.Fails (Site.verified V) a v :=
    (not_congr stay).trans (not_not.trans left)
  refine ⟨x,w,back.full.1,back,⟨[true],rfl,back⟩,ok,gone,?_⟩
  intro r hr
  exact ⟨((back_iff hr x w _).mp back).2,(root_pick hr back).trans ok⟩

/-- A fixed, original reader can compare two selections on the SAME satisfiable
word to learn whether the indicated replacement preserves its own output. -/
theorem own_gate {r : Reader} (hr : Correct r) {n k : ℕ} (s : Site n 1 k) (a : Wire k) :
    ∃ x : Word, Live x [true] ∧ Live x [] ∧
      (pick r x [] = pick r x [true] ↔ ∀ v, (s.bypass a).run v 0 = s.original.run v 0) ∧
      (pick r x [true] ∉ image x 0 ↔ ∃ v, (s.bypass a).run v 0 ≠ s.original.run v 0) := by
  obtain ⟨x,w,hw,back,_,_,gone,all⟩ := gate s s.original.own a
  obtain ⟨eq,test⟩ := all r hr
  refine ⟨x,back.live,⟨w,hw,w,rfl⟩,?_,?_⟩
  · rw [eq]; exact test.trans (s.original.own_iff _)
  · rw [eq,gone]
    apply exists_congr
    intro v
    constructor
    · rintro ⟨_,_,bad⟩ h
      exact bad ((s.original.own_spec _ _).mpr h)
    · intro ne
      exact ⟨s.original.run v,(s.original.own_spec _ _).mpr rfl,
        fun h => ne ((s.original.own_spec _ _).mp h)⟩

/-- No minimum gate, circuit or length is chosen before the reader. -/
theorem same_solver (he : Complexity.P = Complexity.NP) :
    ∃ r : Reader, Correct r ∧ ∀ n d, ∃ C : Net 1 (n+d),
      OwnReader.Minimal (OwnReader.slice r n d) C ∧
      ∀ i, i < C.cost → ∃ k, ∃ s : Site (n+d) 1 k, s.original = C ∧ s.pre.len = i ∧
        ∀ a : Wire k, ∃ x : Word, Live x [true] ∧ Live x [] ∧
          (pick r x [true] ∉ image x 0 ↔ ∃ v, (s.bypass a).run v 0 ≠ s.original.run v 0) ∧
          pick r x [true] ∈ image x 1 ∧ pick r x [true] ∉ image x 0 ∧
          pick r x [] ≠ pick r x [true] := by
  obtain ⟨r,hr,all⟩ := OwnReader.from_collapse he
  refine ⟨r,hr,fun n d => ?_⟩
  obtain ⟨C,hc,sites⟩ := all n d
  refine ⟨C,hc,fun i hi => ?_⟩
  obtain ⟨k,s,hs,len,fail⟩ := sites i hi
  refine ⟨k,s,hs,len,fun a => ?_⟩
  obtain ⟨v,hv⟩ := (fail a).2
  have bad : (s.bypass a).run v 0 ≠ s.original.run v 0 := by rw [hs,hc.1]; exact hv
  obtain ⟨x,live,root,stay,drop⟩ := own_gate hr s a
  have hb := (back_iff hr x (pick r x [true]) [true]).mpr ⟨live,rfl⟩
  exact ⟨x,live,root,drop,⟨[true],rfl,hb⟩,drop.mpr ⟨v,bad⟩,fun e => bad (stay.mp e v)⟩
end SolverImage
