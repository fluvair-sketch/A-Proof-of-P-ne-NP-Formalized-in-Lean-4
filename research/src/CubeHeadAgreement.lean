import CubeHeadMeeting

/-! A one-bit pasting criterion, followed by a result about every
globally correct repair program. Membership of the centre in Q is
never assumed in the pasting criterion. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own FinalWeave.Cube Feedback.Native Drop
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {x y z c d : W} {T : Finset W}
variable {C G : RawCircuit} {q : Polynomial ℕ} {A R : W → W}

theorem paste (head : home M pad x) (xt : x∈T) (xz : x≠z)
    (first : agrees (Shore.page M pad) c (T.erase x).toList)
    (second : agrees (Shore.page M pad) d (T.erase z).toList)
    (share : fact (Select.packet M pad) d → fact (Select.packet M pad) c) :
    agrees (Shore.page M pad) c T.toList := by
  have yes := second.2 x (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨xz,xt⟩))
  refine ⟨first.1,fun r h => ?_⟩
  by_cases eq : r=x
  · subst r
    exact (answer_fact head).mpr (share ((answer_fact head).mp yes))
  exact first.2 _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨eq,Finset.mem_toList.mp h⟩))

theorem two_faces (e : Meeting M pad T x y C G) (xz : x≠z) (yz : y≠z)
    (first : agrees (Shore.page M pad) c (T.erase x).toList)
    (second : agrees (Shore.page M pad) d (T.erase z).toList) :
    let p := Shore.page M pad
    let P := Select.packet M pad
    demand p c y ∧ demand p d y ∧ ¬fact P c ∧ fact P d := by
  have bit := second.2 _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨xz,e.left⟩))
  refine ⟨first.2 _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨Ne.symm e.different,e.right⟩)),
    second.2 _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨yz,e.right⟩)),?_,
    (answer_fact e.head).mp bit⟩
  intro same
  exact e.core.whole ⟨_,paste e.head e.left xz first second (fun _ => same)⟩

def repairAt (A : W → W) (p : W) (T : Finset W) (r : W) :=
  Feedback.Native.print A p (T.erase r).toList

theorem paid (g : Core (Shore.page M pad) T) (a : chooses A) (u : z∈T) :
    agrees (Shore.page M pad) (repairAt A (Shore.page M pad) T z) (T.erase z).toList :=
  FinalWeave.Cube.faces g a _ (Finset.erase_ssubset u)

theorem global_replies (e : Meeting M pad T x y C G) (u : z∈T) (xz : x≠z) (yz : y≠z)
    (a : chooses A) (audit : Crossing.contest R) (h : Contract q) :
    let p := Shore.page M pad
    let P := Select.packet M pad
    let l := repairAt A p T x
    let r := repairAt A p T z
    demand p l y ∧ demand p r y ∧ ¬fact P l ∧ fact P r ∧
      sample q p l (takeRow q R (pair p l))=normal true ∧
      sample q p r (takeRow q R (pair p r))=normal true ∧
      output (restrictTo p l T)=0xd93 ∧ output (restrictTo p r T)=0xd93 ∧
      output (restrictTo p l (T.erase x))=1 ∧ output (restrictTo p r (T.erase z))=1 := by
  have left := paid e.core a e.left
  have right := paid e.core a u
  obtain ⟨h1,h2,h3,h4⟩ := two_faces e xz yz left right
  have bad := negative e.core
  exact ⟨h1,h2,h3,h4,
    (extract h audit _ _).2.2.1.trans (on_bad h bad left.1),
    (extract h audit _ _).2.2.1.trans (on_bad h bad right.1),
    (congrArg output (whole e.core left.1)).trans words.2,
    (congrArg output (whole e.core right.1)).trans words.2,
    (congrArg output (from_code left)).trans words.1,
    (congrArg output (from_code right)).trans words.1⟩

end
end KnotRoundTrip.Next.Saturation.Head
