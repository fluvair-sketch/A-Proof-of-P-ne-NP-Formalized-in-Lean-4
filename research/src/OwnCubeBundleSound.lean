import OwnCubeBundleData

/-! One compressed certificate enforces exactly one and the same
core for every listed position. Each individual code only misses its
own listed row inside that core. It may miss unlisted rows elsewhere. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p u b c r : W} {S : List W} {T : Finset W} {i : ℕ}

theorem page_pack (p : W) (S : List W) : page (pack p S)=p := by rw [page,pack,pairFst_pair]
theorem count_pack (p : W) (S : List W) : count (pack p S)=S.length := by
  rw [count,pack,pairSnd_pair,pairFst_pair,List.length_replicate]

theorem line_pack (ok : widthOK p S) (m : i<S.length) : line (pack p S) i=S[i] := by
  rw [line,page_pack,data,pack,pairSnd_pair,pairSnd_pair]
  exact flatten_row ok m

def Inside (u b : W) (T : Finset W) :=
  ∀ i<count u, line u i∈T ∧ (copy u b i).length≤(page u).length^3 ∧
    ∀ z∈T, (¬demand (page u) (copy u b i) z ↔ z=line u i)

theorem sound (cert : certificate u b) :
    ∃ T, Core (page u) T ∧ Inside u b T ∧ ∀ z∈T, allowed u b z := by
  obtain ⟨V,mem⟩ := pool (Shore.width (page u))
  let H := V.filter (allowed u b)
  have keep (z : W) : z∈H ↔ allowed u b z := by
    rw [Finset.mem_filter,mem]; exact ⟨And.right,fun a => ⟨a.1,a⟩⟩
  have no : ¬fits (page u) H := by
    rintro ⟨c,fee,pass⟩
    obtain ⟨z,yes,bad⟩ := cert.2 c fee
    exact bad (pass z (Finset.mem_toList.mpr ((keep z).mpr yes)))
  obtain ⟨T,sub,core⟩ := inside_core (fun z m => ((keep _).mp m).1) no
  have all : ∀ z∈T, allowed u b z := fun z m => (keep z).mp (sub m)
  refine ⟨T,core,?_,all⟩
  intro i m
  obtain ⟨fee,bad,_⟩ := cert.1 i m
  have only (z) (a : z∈T) : ¬demand (page u) (copy u b i) z ↔ z=line u i :=
    ⟨fun no => ((all _ a).2 i m).resolve_right no,fun e => e.symm ▸ bad⟩
  refine ⟨?_,fee,only⟩
  by_contra missing
  refine core.whole ⟨_,fee,fun z a => ?_⟩
  have hit := Finset.mem_toList.mp a
  exact Classical.byContradiction fun n => missing (((only _ hit).mp n) ▸ hit)

theorem complete (core : Core (page u) T) (inside : Inside u b T) : certificate u b := by
  have allow (z : W) (m : z∈T) : allowed u b z := by
    refine ⟨core.typed z m,fun i h => ?_⟩
    have only := (inside i h).2.2 z m
    exact or_iff_not_imp_left.mpr (fun neq => Classical.byContradiction (fun bad => neq (only.mp bad)))
  constructor
  · intro i m
    obtain ⟨h,fee,one⟩ := inside i m
    exact ⟨fee,(one _ h).mpr rfl,allow _ h⟩
  intro c fee
  by_contra! pass
  exact core.whole ⟨_,fee,fun z m => pass z (allow _ (Finset.mem_toList.mp m))⟩

theorem same_core : certificate u b ↔ ∃ T, Core (page u) T ∧ Inside u b T :=
  ⟨fun cert => by obtain ⟨T,h,k,_⟩ := sound cert;exact ⟨T,h,k⟩,
    fun ⟨_,core,h⟩ => complete core h⟩

theorem listed (ok : widthOK p S) :
    (∀ i<count (pack p S), line (pack p S) i∈T) ↔ S.toFinset⊆T := by
  rw [count_pack]
  constructor
  · intro h v m
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp m)
    rw [←line_pack ok l]
    exact h _ l
  intro sub i h
  rw [line_pack ok h]
  exact sub (List.mem_toFinset.mpr (List.getElem_mem h))

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.same_core
#print axioms CoastlineQ.Own.Cube.Bundle.listed
