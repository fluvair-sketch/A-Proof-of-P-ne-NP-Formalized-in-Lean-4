import VLInventory
import LiftBoard

/-! A direct reduction to the old paired signature on real instances.
For even m, the 2^m public/hidden query pairs coincide at level 2,
but only the public branch lives if the original SAT input is false.
The same tags can be used for a uniform sparse-error argument. -/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip PNP
open Source (Word)
open LivePairs (Query yes view)
open Anchor (board)
variable {m k L : ℕ} {x t : Word}

def hidden (t : Word) := t++PanelFormula.candidate Pinned.switch
def opened (t : Word) := t++Pinned.easy
def q (m : ℕ) (x t : Word) : Query := (board m x,hidden t)
def v (m : ℕ) (x t : Word) : Query := (board m x,opened t)

theorem fp {u : Word → Word} (hu : u∈FP) : (fun z => hidden (u z))∈FP :=
  Cobham.appendFn_mem_FP hu (constFn_mem_FP _)

theorem tag_length (e : t.length=m) : (hidden t).length=m+8 ∧ (opened t).length=m+8 := by
  simp [hidden,opened,PanelFormula.length_candidate,Pinned.easy_length,e]

theorem located (e : t.length=m) (le : (board m x).length+1≤L) :
    q m x t ∈ domain L ∧ v m x t ∈ domain L := by
  obtain ⟨a,b⟩ := tag_length e
  have h := Anchor.ample m x
  simp only [member,q,v];omega

theorem always (x : Word) (e : t.length=m) : yes (v m x t) :=
  ⟨opened t,Anchor.trivial_yes x e,List.prefix_rfl⟩

theorem gate (e : t.length=m) (z : Word) :
    Assignment.get (Anchor.fill (board m x) (hidden t ++ z)) (6+m)=false := by
  have small : 6+m < (hidden t ++ z).length := by
    rw [List.length_append,(tag_length e).1];omega
  rw [Anchor.fill,Assignment.get,List.getElem?_append_left small,
    List.getElem?_append_left (by rw [(tag_length e).1];omega),hidden,
    List.getElem?_append_right (by omega),e,Nat.add_sub_cancel]
  rfl

theorem answer (x : Word) (e : t.length=m) : yes (q m x t) ↔ x∈SAT.language := by
  constructor
  · rintro ⟨w,sat,z,rfl⟩
    have good : ThreeSAT.Witness (board m x) (hidden t++z) := sat
    refine Anchor.sound (m:=m) ⟨Anchor.written good,?_⟩
    rw [Anchor.payload_send,gate e]
  · intro sat
    obtain ⟨z,ok⟩ := Anchor.hidden_yes m sat e
    rw [← List.append_assoc] at ok
    exact ⟨_,ok,z,rfl⟩

theorem distinct (m : ℕ) (x : Word) : Function.Injective (q m x) := by
  intro s t eq
  have e : hidden s=hidden t := congrArg Prod.snd eq
  simpa [hidden] using e

theorem lower {n : ℕ} (space : n≤2^m) (x : Word)
    (bad : ∀ i<n, q m x (Nat.toBitsLE m i)∈missed k L) : n ≤ defect k L := by
  let f := fun i : Fin n => q m x (Known.tags m i)
  have inj : Function.Injective f := (distinct _ _).comp (Known.distinct space)
  have sub : Finset.univ.image f ⊆ missed k L := by
    rintro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact bad i.val i.isLt
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at le
  exact le

theorem level_two (even : m%2=0) (negative : x ∉ SAT.language)
    (le : (board m x).length+1≤L) : 2^m ≤ defect 2 L := by
  apply lower (m:=m) le_rfl x
  intro i _
  let t := Nat.toBitsLE m i
  have len : t.length=m := Nat.length_toBitsLE _ _
  obtain ⟨l,r⟩ := located len le
  have same : view 2 (q m x t)=view 2 (v m x t) :=
    Lift.slot_match (board m x) t (by rw [len];exact even) Pinned.switch Weave.OddCube.origin
  exact wrong.mpr ⟨l,mt (answer x len).mp negative,v m x t,on.mpr ⟨r,always _ len⟩,same⟩

theorem infinitely_many (k : ℕ) (small : k≤2) (B : ℕ) :
    ∃ L≥B, 2^(2*B) ≤ defect k L := by
  let bad := ThreeSAT.falseFormula.encode
  have no : bad ∉ SAT.language := by
    intro yes
    have sat := (CNFSAT.encode_mem_language_iff ThreeSAT.falseFormula).mp yes
    exact ThreeSAT.falseFormula_not_satisfiable sat
  let L := (board (2*B) bad).length+1+B
  exact ⟨L,by unfold L;omega,le_trans
    (level_two (by omega) no (show (board (2*B) bad).length+1≤L by unfold L;omega))
    ((monotone 2 L).2 small)⟩

end
end VerifierLift.Inventory
