import OwnCubePreference
import CubeInit
import CubeReplace

/-! The all-negative guard can fail only an INIT challenge. Each
such challenge has interchangeable names, so no one of those names
is compulsory. Once the whole common set has been retained, a valid
reply misses at least one minimal core of the same page. -/
namespace CoastlineQ.Own.Cube
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p c x : W} {A R : W → W} {S : List W} {T : Finset W}

theorem core_exists (valid : p ∈ Shore.dom) (no : p ∉ Shore.Q) :
    ∃ T, Core p T := by
  obtain ⟨V,types⟩ := pool (Shore.width p)
  have fail : ¬ fits p V := by
    rintro ⟨w,fee,test⟩
    exact no ((Shore.original _).mpr ⟨valid,w,fee,fun y h =>
      test _ (Finset.mem_toList.mpr ((types y).mpr h))⟩)
  obtain ⟨U,_,core⟩ := inside_core (fun y g => (types y).mp g) fail
  exact ⟨U,core⟩

/-- Remove a specified INIT name, preserving all other members and
the cardinality of the supplied core. -/
theorem avoid_init (valid : p ∈ Shore.dom) (core : Core p T)
    (tag : Saturation.Aliases.init p x) :
    ∃ U, Core p U ∧ x ∉ U ∧ U.card = T.card ∧ T.erase x ⊆ U := by
  by_cases present : x ∈ T
  · obtain ⟨V,size,same⟩ := Saturation.Aliases.group tag
    have many : 1 < V.card := by
      rw [size,Saturation.Aliases.clock_width valid]
      exact Nat.one_lt_two_pow (by omega)
    have other : ¬ V ⊆ ({x} : Finset W) := by
      intro inc
      have small := Finset.card_le_card inc
      rw [Finset.card_singleton] at small
      omega
    obtain ⟨y,m,ne⟩ := Finset.not_subset.mp other
    have diff : x ≠ y := fun e => ne (Finset.mem_singleton.mpr e.symm)
    obtain ⟨fresh,new⟩ := Saturation.Aliases.change core present (same _ m)
    refine ⟨_,new,?_,?_,Finset.subset_insert _ _⟩
    · exact fun h => Finset.notMem_erase x T ((Finset.mem_insert.mp h).resolve_left diff)
    rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_add_one present]
  exact ⟨T,core,present,rfl,Finset.erase_subset _ _⟩

theorem init_outside (valid : p ∈ Shore.dom) (no : p ∉ Shore.Q)
    (tag : Saturation.Aliases.init p x) : x ∉ forcedSet p := by
  obtain ⟨_,core⟩ := core_exists valid no
  obtain ⟨_,new,miss,_,_⟩ := avoid_init valid core tag
  exact fun required => miss (all_cores new required)

theorem forced_typed (p : W) : widthOK p (forcedSet p).toList :=
  fun _ h => (member.mp (Finset.mem_toList.mp h)).1

theorem avoid_optional (width : x.length = Shore.width p) (out : x ∉ forcedSet p) :
    ∃ U, Core p U ∧ x ∉ U := by
  by_contra none
  exact out (member.mpr ⟨width,fun U core =>
    Classical.byContradiction (fun absent => none ⟨U,core,absent⟩)⟩)

private theorem rejects (valid : p ∈ Shore.dom) (no : p ∉ Shore.Q)
    (pick : chooses A) (audit : Crossing.contest R) (typed : widthOK p S)
    (possible : ∃ c, agrees p c S) :
    agrees p (Feedback.Native.print A p S) S ∧
      (reply A R p S).length = Shore.width p ∧
      ¬ demand p (Feedback.Native.print A p S) (reply A R p S) := by
  have pass := pick p S typed possible
  exact ⟨pass,(audit p valid _).mp (fun g =>
    no ((Shore.original _).mpr ⟨valid,_,pass.1,g⟩))⟩

/-- The exact change of regime for a feasible list, even with
duplicates. The reverse implication is where preference is used. -/
theorem reply_iff (valid : p ∈ Shore.dom) (no : p ∉ Shore.Q)
    (pick : chooses A) (prefer : Prefers A) (audit : Crossing.contest R)
    (typed : widthOK p S) (possible : ∃ c, agrees p c S) :
    reply A R p S ∈ forcedSet p ↔ ¬ forcedSet p ⊆ S.toFinset := by
  constructor
  · intro required all
    obtain ⟨pass,_,miss⟩ := rejects valid no pick audit typed possible
    exact miss (pass.2 _ (List.mem_toFinset.mp (all required)))
  exact fun gap => (respond valid no prefer audit typed gap).2.2.1

/-- On any feasible list containing the common set, no preference is
needed. At least one other failed row lies in a core omitting the reply. -/
theorem beyond (valid : p ∈ Shore.dom) (no : p ∉ Shore.Q)
    (pick : chooses A) (audit : Crossing.contest R) (typed : widthOK p S)
    (possible : ∃ c, agrees p c S) (full : forcedSet p ⊆ S.toFinset) :
    let c := Feedback.Native.print A p S
    let y := reply A R p S
    agrees p c S ∧ y.length = Shore.width p ∧ ¬ demand p c y ∧ y ∉ forcedSet p ∧
      ∃ U, Core p U ∧ y ∉ U ∧ ∃ z ∈ U, z ≠ y ∧ ¬ demand p c z := by
  obtain ⟨pass,width,miss⟩ := rejects valid no pick audit typed possible
  have out : reply A R p S ∉ forcedSet p :=
    fun h => miss (pass.2 _ (List.mem_toFinset.mp (full h)))
  obtain ⟨U,core,skip⟩ := avoid_optional width out
  refine ⟨pass,width,miss,out,U,core,skip,?_⟩
  by_contra none
  apply core.whole
  refine ⟨_,pass.1,fun z m => ?_⟩
  have hit := Finset.mem_toList.mp m
  exact Classical.byContradiction (fun bad =>
    none ⟨z,hit,fun eq => skip (eq ▸ hit),bad⟩)

variable {j : ℕ} (M : TM j) (pad : ℕ) {B : RawCircuit}

theorem cold_pass (no : Shore.page M pad ∉ Shore.Q)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B) :
    ∀ y ∈ forcedSet (Shore.page M pad), demand (Shore.page M pad) B.encode y := by
  have valid : Shore.page M pad ∈ Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  intro y required
  exact Classical.byContradiction (fun bad =>
    init_outside valid no (Saturation.Aliases.cold_failure off bad) required)

theorem cold_agrees (no : Shore.page M pad ∉ Shore.Q)
    (short : B.encode.length ≤ (Shore.page M pad).length^3)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B) :
    agrees (Shore.page M pad) B.encode (forcedSet (Shore.page M pad)).toList :=
  ⟨short,fun y m => cold_pass M pad no off y (Finset.mem_toList.mp m)⟩

theorem proper_core (short : B.encode.length ≤ (Shore.page M pad).length^3)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B)
    (core : Core (Shore.page M pad) T) : forcedSet (Shore.page M pad) ⊂ T := by
  have no : Shore.page M pad ∉ Shore.Q := by
    intro yes
    obtain ⟨_,w,fee,good⟩ := (Shore.original _).mp yes
    exact core.whole ⟨w,fee,fun z m => good z (core.typed _ (Finset.mem_toList.mp m))⟩
  exact ⟨all_cores core,fun covered => core.whole
    (Saturation.Aliases.subface covered ⟨_,cold_agrees M pad no short off⟩)⟩

theorem escape (no : Shore.page M pad ∉ Shore.Q)
    (short : B.encode.length ≤ (Shore.page M pad).length^3)
    (off : Bare.Controls (Select.packet M pad) (fun _ => False) B)
    (pick : chooses A) (audit : Crossing.contest R) :
    let p := Shore.page M pad
    let S := (forcedSet p).toList
    let c := Feedback.Native.print A p S
    let y := reply A R p S
    agrees p c S ∧ y.length = Shore.width p ∧ ¬ demand p c y ∧ y ∉ forcedSet p ∧
      ∃ U, Core p U ∧ y ∉ U ∧ ∃ z ∈ U, z ≠ y ∧ ¬ demand p c z := by
  have valid : Shore.page M pad ∈ Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  exact beyond valid no pick audit (forced_typed _) ⟨_,cold_agrees M pad no short off⟩
    (by rw [Finset.toList_toFinset])

end
end CoastlineQ.Own.Cube
#print axioms CoastlineQ.Own.Cube.avoid_init
#print axioms CoastlineQ.Own.Cube.cold_agrees
#print axioms CoastlineQ.Own.Cube.proper_core
#print axioms CoastlineQ.Own.Cube.reply_iff
#print axioms CoastlineQ.Own.Cube.beyond
#print axioms CoastlineQ.Own.Cube.escape
