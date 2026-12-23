import VLBoxAccess

/-! Connect the actual fixed-word reader to the arbitrary-precision
rank theorem. No accepted corner is supplied to the entry generator. -/
namespace VerifierLift.Lattice.Access
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
variable {n k t : ℕ} {x : Word}

def fits (r u : Big n k) := ∀ i, (r i).val<k ∧
  ((u i).val=(r i).val ∨ (u i).val=(r i).val+1)
def result (r u : Big n k) : Cube n := fun i => decide ((r i).val < (u i).val)

theorem truth (r u : Big n k) (V : Cube n → Prop) :
    table V Finset.univ r u=1 ↔ fits r u ∧ V (result r u) := by
  have h : table V Finset.univ r u=1 ↔ ∃ v : Small n k, place v=r ∧ hit V v u := by
    simp [table]
  rw [h]
  constructor
  · rintro ⟨v,rfl,eq,ok⟩
    refine ⟨fun i => ⟨(v i).isLt,?_⟩,ok⟩
    have e := congrArg Fin.val (congrFun eq i)
    change (u i).val=(v i).val ∨ (u i).val=(v i).val+1
    change (v i).val + _ = (u i).val at e
    split at e <;> omega
  · rintro ⟨legal,pass⟩
    let v : Small n k := fun i => ⟨(r i).val,(legal i).1⟩
    refine ⟨v,funext (fun i => Fin.ext rfl),?_,pass⟩
    funext i;apply Fin.ext
    have e := (legal i).2
    change (r i).val + (if decide ((r i).val<(u i).val) then 1 else 0) = (u i).val
    split <;> simp only [decide_eq_true_eq] at * <;> omega

def request (x : Word) (r u : Big (x.length+1) k) := pair x (pair (code r) (code u))

theorem cells (e : k=step x t) (r u : Big (x.length+1) k) (i : Fin (x.length+1)) :
    let z := pair (request x r u) (List.replicate i.val true)
    coord t row z = (r i).val ∧ coord t column z = (u i).val := by
  simp only [coord,row,column,source,request,pairFst_pair,pairSnd_pair,
    List.length_replicate,← e,extract,and_self]

theorem valid (e : k=step x t) (r u : Big (x.length+1) k) :
    legal t (request x r u) ↔ fits r u := by
  have sx : source (request x r u)=x := pairFst_pair _ _
  rw [legal,sx]
  constructor
  · intro h i
    have g := h i.val i.isLt
    rw [unit,pairFst_pair,sx,← e,(cells e r u i).1,(cells e r u i).2] at g
    exact g
  · intro h i hi
    rw [unit,pairFst_pair,sx,← e,(cells e r u ⟨i,hi⟩).1,(cells e r u ⟨i,hi⟩).2]
    exact h ⟨i,hi⟩

theorem proposed_ok (e : k=step x t) (r u : Big (x.length+1) k) :
    proposed t (request x r u)=List.ofFn (result r u) := by
  have sx : source (request x r u)=x := pairFst_pair _ _
  rw [proposed,sx]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,bitAt]
    exact congrArg₂ (fun a b : ℕ => decide (a<b)) (cells e r u ⟨i,hi⟩).1
      (cells e r u ⟨i,hi⟩).2

theorem access (e : k=step x t) (r u : Big (x.length+1) k) :
    nonzero t (request x r u) ↔ table (cert x) Finset.univ r u=1 := by
  have sx : source (request x r u)=x := pairFst_pair _ _
  rw [nonzero,sx,valid e,proposed_ok e,truth]
  rfl

/-- The off-diagonal cross-channel position reads the signal directly. -/
theorem exposed (e : k=step x t) (r u : Big (x.length+1) k) :
    full k (cert x) Pencil.c (.inr (r,true)) (.inr (u,false)) =
      if nonzero t (request x r u) then 1 else 0 := by
  rw [access e]
  simp [full,Pencil.encode,Pencil.base,Pencil.extra,Pencil.c,Matrix.one_apply,Pencil.twist,table]

theorem conclusion (ht : 2≤t) :
    FPPred (nonzero t) ∧
    (∀ x k, k=step x t → ∀ r u : Big (x.length+1) k,
      full k (cert x) Pencil.c (.inr (r,true)) (.inr (u,false)) =
        if nonzero t (request x r u) then 1 else 0) ∧
    NPComplete (highRank t) ∧ NPComplete (highPrice t) ∧
    (highPrice t ∈ P ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ highPrice t ∉ P) :=
  ⟨bit_fp _,fun _ _ e r u => exposed e r u,complete ht⟩

end
end VerifierLift.Lattice.Access
