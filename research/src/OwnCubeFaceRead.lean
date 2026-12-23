import OwnCubeInspect
import OwnCubePair

/-! Every list ordering is allowed. On one execution of an arbitrary
correct chooser for a facet, every uniquely occurring row has to be
read at a bit differing from the omitted row. Neither a preference
nor an upper bound on the refuter is used in this theorem. -/
namespace CoastlineQ.Own.Cube.Inspect
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y c : W} {T : Finset W} {A : W → W} {S L B : List W}
  {k t : ℕ} {M : TM k} {f : Cfg k M.Q} {U : ℕ → ℕ}

structure Facet (p : W) (T : Finset W) (y : W) (S : List W) : Prop where
  core : Core p T
  absent : y∈T
  exactSet : ∀ z, z∈S ↔ z∈T ∧ z≠y

theorem Facet.typed (h : Facet p T y S) : widthOK p S :=
  fun z m => h.core.typed _ ((h.exactSet z).mp m).1

theorem Facet.success (h : Facet p T y S) (pick : chooses A) :
    agrees p (Feedback.Native.print A p S) S ∧ ¬demand p (Feedback.Native.print A p S) y := by
  obtain ⟨c,w,u⟩ := h.core.face _ (Finset.erase_ssubset h.absent)
  have pass := pick p S h.typed ⟨c,w,fun z m => u z
    (Finset.mem_toList.mpr (Finset.mem_erase.mpr ((h.exactSet z).mp m).symm))⟩
  refine ⟨pass,fun ok => h.core.whole ⟨_,pass.1,fun z m => ?_⟩⟩
  by_cases same : z=y
  · exact same.symm ▸ ok
  exact pass.2 _ ((h.exactSet z).mpr ⟨Finset.mem_toList.mp m,same⟩)

theorem Facet.change (h : Facet p T y (L++x::B)) (unique : x∉L++B) :
    Facet p T x (L++y::B) := by
  have old := (h.exactSet x).mp (by simp)
  refine ⟨h.core,old.1,fun z => ?_⟩
  simp only [List.mem_append,List.mem_cons]
  constructor
  · intro m
    rcases m with left|eq|right
    · exact ⟨((h.exactSet z).mp (List.mem_append_left _ left)).1,
        fun e => unique (List.mem_append_left _ (e ▸ left))⟩
    · exact eq.symm ▸ And.intro h.absent (Ne.symm old.2)
    exact ⟨((h.exactSet z).mp (List.mem_append_right _ (List.mem_cons_of_mem _ right))).1,
      fun e => unique (List.mem_append_right _ (e ▸ right))⟩
  rintro ⟨m,ne⟩
  by_cases e : z=y
  · exact Or.inr (Or.inl e)
  have r := (h.exactSet z).mpr ⟨m,e⟩
  simpa only [List.mem_append,List.mem_cons,ne,e,false_or] using r

theorem Facet.diff (h : Facet p T y (L++x::B)) (unique : x∉L++B) (pick : chooses A) :
    Feedback.Native.print A p (L++x::B)≠Feedback.Native.print A p (L++y::B) := by
  intro eq
  have yes := (h.success pick).1.2 x (by simp)
  rw [eq] at yes
  exact ((h.change unique).success pick).2 yes

theorem Facet.all_reads (h : Facet p T y S) (pick : chooses A)
    (run : M.ComputesInTime A U) (reach : M.reachesIn t (M.initCfg (pack p S)) f)
    (endAt : M.halted f) (out : f.output.HasOutput (Feedback.Native.print A p S)) :
    ∀ (L : List W) (x : W) (B : List W), S=L++x::B → x∉L++B →
      ∃ j<x.length, y[j]?≠x[j]? ∧ ∃ s<t, ∃ v, M.reachesIn s (M.initCfg (pack p S)) v ∧
        v.state≠M.qhalt ∧ v.input.head=cellAt p S L.length+j ∧ v.input.head≤s := by
  rintro L x B rfl unique
  have len := (h.typed x (by simp)).trans (h.core.typed y h.absent).symm
  exact observe run (fun z m => h.typed z (List.mem_append_left _ m)) len
    (h.diff unique pick) reach endAt out

theorem last_row (h : Facet p T y (L++[x])) (unique : x∉L) (pick : chooses A)
    (run : M.ComputesInTime A U)
    (reach : M.reachesIn t (M.initCfg (pack p (L++[x]))) f)
    (endAt : M.halted f) (out : f.output.HasOutput (Feedback.Native.print A p (L++[x]))) :
    cellAt p (L++[x]) L.length<t := by
  obtain ⟨j,_,_,s,lt,v,_,_,head,slow⟩ :=
    h.all_reads pick run reach endAt out L x [] rfl (by simpa using unique)
  omega

theorem last_face (f : PairFace p T x y S) : Facet p T y (S++[x]) := by
  refine ⟨f.core,all_cores f.core f.right,fun z => ?_⟩
  simp only [List.mem_append,f.keep,List.mem_singleton]
  constructor
  · rintro (⟨a,_,b⟩|rfl)
    · exact ⟨a,b⟩
    exact ⟨all_cores f.core f.left,f.apart⟩
  rintro ⟨a,b⟩
  by_cases e : z=x
  · exact Or.inr e
  exact Or.inl ⟨a,e,b⟩

theorem last_cost (f : PairFace p T x y S) (pick : chooses A) (run : M.ComputesInTime A U) :
    ∃ t≤U (pack p (S++[x])).length,
      (∃ v, M.reachesIn t (M.initCfg (pack p (S++[x]))) v ∧ M.halted v ∧
        v.output.HasOutput (Feedback.Native.print A p (S++[x]))) ∧
      2*p.length+7+(Shore.width p+2)*S.length<t := by
  obtain ⟨v,s,a,b,c,d⟩ := run (pack p (S++[x]))
  have lt := last_row (last_face f) (fun m => ((f.keep x).mp m).2.1 rfl) pick run b c d
  refine ⟨s,a,⟨v,b,c,d⟩,?_⟩
  rw [cellAt,start,List.length_append,List.length_singleton,Nat.mul_comm S.length] at lt
  rw [Nat.add_mul]
  omega

end
end CoastlineQ.Own.Cube.Inspect
#print axioms CoastlineQ.Own.Cube.Inspect.Facet.all_reads
#print axioms CoastlineQ.Own.Cube.Inspect.last_cost
