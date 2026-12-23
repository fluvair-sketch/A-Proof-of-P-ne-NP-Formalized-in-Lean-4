import OwnCubeBundleGame

/-! Extending a list while preserving the literal bytes of all
previous witnesses. The additional private witness for the chosen
row may differ from the challenge that the program has to refute. -/
namespace CoastlineQ.Own.Cube.Bundle
open Complexity
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p b c r : W} {S : List W} {T : Finset W} {i : ℕ}

def Alone (p : W) (T : Finset W) (c r : W) :=
  r∈T ∧ c.length≤p.length^3 ∧ ∀ z∈T, (¬demand p c z ↔ z=r)

def AllAt (p : W) (S : List W) (b : W) (T : Finset W) :=
  ∀ i, ∀ h : i<S.length, Alone p T (copy (pack p S) b i) S[i]

theorem same_positions (typed : widthOK p S) :
    Inside (pack p S) b T ↔ AllAt p S b T := by
  unfold Inside AllAt Alone
  rw [count_pack,page_pack]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro m
  rw [line_pack typed m]

theorem frozen (typed : widthOK p S) :
    certificate (pack p S) b ↔ ∃ T, Core p T ∧ AllAt p S b T := by
  rw [same_core]
  simp only [page_pack,same_positions typed]

theorem old_bytes (fee : c.length≤p.length^3) :
    copy (pack p (r::S)) (pad p c++b) (i+1) = copy (pack p S) b i := by
  rw [copy,copy,page_pack,page_pack,row,row,Nat.succ_mul,Nat.add_comm (i*stride p),
    ←List.drop_drop,←padded fee,List.drop_left,padded fee]

theorem new_bytes (fee : c.length≤p.length^3) :
    copy (pack p (r::S)) (pad p c++b) 0=c := by
  rw [copy,page_pack,row,zero_mul,List.drop_zero,List.take_left' (padded fee),pad,pairFst_pair]

theorem extend_table (fee : c.length≤p.length^3) :
    AllAt p (r::S) (pad p c++b) T ↔ Alone p T c r ∧ AllAt p S b T := by
  constructor
  · intro plus
    refine ⟨?_,fun j m => ?_⟩
    · have elem := plus 0 (by simp)
      rw [new_bytes fee] at elem
      exact elem
    have elem := plus (j+1) (by simpa using m)
    rw [old_bytes fee] at elem
    exact elem
  rintro ⟨a,v⟩ j m
  cases j with
  | zero => rw [new_bytes fee];exact a
  | succ j => rw [old_bytes fee];exact v j (by simpa using m)

theorem AllAt.sub (a : AllAt p S b T) : S.toFinset⊆T := by
  intro z m
  obtain ⟨j,g,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp m)
  exact (a j g).1

def Continue (p : W) (S : List W) (b c r : W) :=
  r.length=Shore.width p ∧ c.length≤p.length^3 ∧
    certificate (pack p (r::S)) (pad p c++b)

theorem tied (ok : widthOK p S) :
    Continue p S b c r ↔ ∃ T, Core p T ∧ Alone p T c r ∧ AllAt p S b T := by
  constructor
  · rintro ⟨len,fee,cert⟩
    have typed : widthOK p (r::S) := by
      intro z m
      rcases List.mem_cons.mp m with rfl|l
      · exact len
      exact ok z l
    obtain ⟨T,core,a⟩ := (frozen typed).mp cert
    exact ⟨T,core,(extend_table fee).mp a⟩
  rintro ⟨T,core,f,old⟩
  have len := core.typed r f.1
  have typed : widthOK p (r::S) := by
    intro z m
    rcases List.mem_cons.mp m with rfl|l
    · exact len
    exact ok z l
  exact ⟨len,f.2.1,(frozen typed).mpr ⟨T,core,(extend_table f.2.1).mpr ⟨f,old⟩⟩⟩

theorem extend_challenge (ok : widthOK p S) (cert : certificate (pack p S) b)
    {v : W} (fee : v.length≤p.length^3) :
    ∃ r c, ¬demand p v r ∧ Continue p S b c r := by
  obtain ⟨T,core,all⟩ := (frozen ok).mp cert
  have failed : ∃ r∈T, ¬demand p v r := by
    by_contra! nope
    exact core.whole ⟨v,fee,fun _ m => nope _ (Finset.mem_toList.mp m)⟩
  obtain ⟨r,inT,bad⟩ := failed
  obtain ⟨c,room,only⟩ := missing core inT
  exact ⟨r,c,bad,(tied ok).mpr ⟨T,core,⟨inT,room,only⟩,all⟩⟩

theorem tension (ok : widthOK p S) (new : Continue p S b c r)
    (outside : r∉S) : agrees p c S ∧ ¬demand p c r ∧
      ∀ i, ∀ h : i<S.length, let d := copy (pack p S) b i
        demand p d r ∧ ¬demand p d S[i] ∧ c≠d := by
  obtain ⟨T,_,f,old⟩ := (tied ok).mp new
  have miss := (f.2.2 _ f.1).mpr rfl
  have pass (z) (m : z∈S) : demand p c z := Classical.byContradiction fun bad =>
    outside (((f.2.2 z (old.sub (List.mem_toFinset.mpr m))).mp bad) ▸ m)
  refine ⟨⟨f.2.1,pass⟩,miss,fun i hi => ?_⟩
  obtain ⟨mem,_,only⟩ := old i hi
  have diff : r≠S[i] := fun e => outside (e.symm ▸ List.getElem_mem hi)
  have hit := (only _ mem).mpr rfl
  exact ⟨Classical.byContradiction (fun m => diff ((only r f.1).mp m)),hit,
    fun e => hit (e ▸ pass _ (List.getElem_mem hi))⟩

end
end CoastlineQ.Own.Cube.Bundle
#print axioms CoastlineQ.Own.Cube.Bundle.tied
#print axioms CoastlineQ.Own.Cube.Bundle.extend_challenge
#print axioms CoastlineQ.Own.Cube.Bundle.tension
