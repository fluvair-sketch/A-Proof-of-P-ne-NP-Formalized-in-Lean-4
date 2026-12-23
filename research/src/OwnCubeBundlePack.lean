import OwnCubeBundleSound

/-! Short per-row witnesses suffice to prove joint extendibility.
The linear list factor in the auxiliary certificate is paid and
is never part of a single proposed guard for Q. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p u c r : W} {S : List W} {T : Finset W}

theorem missing (core : Core p T) (hit : r∈T) :
    ∃ c : W, c.length≤p.length^3 ∧ ∀ z∈T, (¬demand p c z ↔ z=r) := by
  obtain ⟨c,fee,ok⟩ := core.face _ (Finset.erase_ssubset hit)
  have yes (z : W) (m : z∈T) (diff : z≠r) : demand p c z :=
    ok z (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨diff,m⟩))
  have no : ¬demand p c r := by
    intro y
    apply core.whole
    refine ⟨c,fee,fun z m => ?_⟩
    by_cases eq : z=r
    · exact eq.symm ▸ y
    exact yes z (Finset.mem_toList.mp m) eq
  exact ⟨c,fee,fun z m => ⟨fun bad => Classical.byContradiction fun ne => bad (yes z m ne),
    fun e => e.symm ▸ no⟩⟩

def pad (p c : W) := pair c (List.replicate (2*(p.length^3-c.length)) false)

theorem padded (h : c.length≤p.length^3) : (pad p c).length=stride p := by
  rw [pad,pair_length,List.length_replicate,stride]
  omega

theorem flat_size {d : ℕ} (h : ∀ r∈S, r.length=d) : S.flatten.length=d*S.length := by
  induction S with
  | nil => simp
  | cons a s ih =>
    have w := h a (List.mem_cons_self ..)
    rw [List.flatten_cons,List.length_append,w,ih (fun _ g => h _ (List.mem_cons_of_mem _ g)),
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem cost (u : W) : stride (page u)*count u≤budget.eval u.length := by
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  have price : (page u).length^3≤u.length^3 := Nat.pow_le_pow_left (pairFst_length_le u) _
  exact Nat.mul_le_mul (by unfold stride;omega)
    ((pairFst_length_le (pairSnd u)).trans (pairSnd_length_le u))

theorem table {L : Fin (count u) → W} (fit : ∀ i, (L i).length≤(page u).length^3) :
    ∃ b : W, b.length=stride (page u)*count u ∧
      ∀ i : Fin (count u), copy u b i.val=L i := by
  let s := List.ofFn (fun i => pad (page u) (L i))
  have len : s.length=count u := List.length_ofFn
  have ok : ∀ v∈s, v.length=stride (page u) := by
    intro v m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact padded (fit i)
  refine ⟨s.flatten,(flat_size ok).trans (congrArg (fun n => stride (page u)*n) len),
    fun i => ?_⟩
  rw [copy,flatten_row ok (i.isLt.trans_eq len.symm)]
  simp only [s,List.getElem_ofFn,Fin.eta,pad,pairFst_pair]

theorem pack_core (core : Core (page u) T) (kept : ∀ i<count u, line u i∈T) :
    ∃ b : W, b.length=stride (page u)*count u ∧ Inside u b T := by
  choose L h using fun i : Fin (count u) => missing core (kept _ i.isLt)
  obtain ⟨b,len,read⟩ := table (u:=u) (L:=L) (fun i => (h i).1)
  refine ⟨b,len,fun i m => ?_⟩
  rw [read ⟨i,m⟩]
  exact ⟨kept i m,h ⟨i,m⟩⟩

theorem criterion (u : W) :
    Possible u ↔ ∃ T, Core (page u) T ∧ ∀ i<count u, line u i∈T := by
  constructor
  · rintro ⟨_,_,cert⟩
    obtain ⟨T,core,inside⟩ := same_core.mp cert
    exact ⟨T,core,fun i m => (inside i m).1⟩
  rintro ⟨T,core,keep⟩
  obtain ⟨b,len,check⟩ := pack_core core keep
  exact ⟨b,len.trans_le (cost u),complete core check⟩

theorem extend_iff (typed : widthOK p S) :
    Possible (pack p S) ↔ Extend p S := by
  simp only [criterion,page_pack,listed typed,Extend]

theorem exact_price (typed : widthOK p S) :
    Extend p S ↔ ∃ b : W, b.length=(2*p.length^3+2)*S.length ∧ certificate (pack p S) b := by
  rw [←extend_iff typed]
  constructor
  · intro can
    obtain ⟨_,core,kept⟩ := (criterion _).mp can
    obtain ⟨b,size,inside⟩ := pack_core core kept
    rw [page_pack,count_pack,stride] at size
    exact ⟨b,size,complete core inside⟩
  rintro ⟨b,len,h⟩
  have upper := cost (pack p S)
  rw [page_pack,count_pack,stride] at upper
  exact ⟨b,len.trans_le upper,h⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.criterion
#print axioms CoastlineQ.Own.Cube.Bundle.extend_iff
#print axioms CoastlineQ.Own.Cube.Bundle.exact_price
