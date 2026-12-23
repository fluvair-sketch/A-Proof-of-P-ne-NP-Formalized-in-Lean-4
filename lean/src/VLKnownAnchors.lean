import VLKnownRows

/-!
The two displayed addresses differ solely in the first free payload
bit. The smaller address is an explicit common solution for the two
questions. Many misses by the proposal still force independent rows.
-/
namespace VerifierLift.Known
noncomputable section
open scoped Classical
open Complexity BarrierRoundTrip
open Source (Word)
open Anchor (board anchor hit)
open Loop (name)
variable {m : ℕ} {x t y : Word} {K : Type} [Fintype K]

theorem lower_tag (y t : Word) :
    earlier (anchor y (true::t))=anchor y (false::t) ∧
    anchor y (false::t)<anchor y (true::t) := by
  let r := (t++Pinned.easy) ++ List.replicate (y.length+1-((t++Pinned.easy).length+1)) false
  have e (s : Bool) : anchor y (s::t)=true::s::s::pair r [false] := by
    simp only [anchor,Anchor.send,Anchor.fill,List.cons_append,List.length_cons,pair_cons_eq,r]
  rw [e,e]
  exact ⟨rfl,List.cons_lt_cons_self.mpr (List.cons_lt_cons_iff.mpr (Or.inl (by decide)))⟩

theorem good (x : Word) (eq : t.length=m) :
    eligible (board (m+1) x) (anchor (board (m+1) x) (true::t)) := by
  have a := Anchor.anchor_good x (t:=true::t) (m:=m+1) (by rw [List.length_cons,eq])
  have b := Anchor.anchor_good x (t:=false::t) (m:=m+1) (by rw [List.length_cons,eq])
  obtain ⟨e,l⟩ := lower_tag (board (m+1) x) t
  rw [eligible,e]
  exact ⟨a,b,Or.inr ⟨a.1,l⟩⟩

theorem independent (f : Word → Word) (sat : x ∈ SAT.language)
    (t : K → Word) (size : ∀ i, (t i).length=m) (inj : Function.Injective t)
    (fail : ∀ i, ¬hit f (m+1) x (true::t i)) :
    Fintype.card K ≤ debt f (board (m+1) x) := by
  let y := board (m+1) x
  let r := fun i => anchor y (true::t i)
  have len (i) : (true::t i).length=m+1 := by rw [List.length_cons,size]
  have valid (i) : eligible y (r i) := good x (size i)
  have distinct : Function.Injective r := by
    intro i j eq
    exact inj (List.cons.inj (Anchor.injective y ((len i).trans (len j).symm) eq)).2
  choose w hw using (fun i => Anchor.block sat (len i))
  apply Anchor.minor (restricted f y) (name y ∘ r) (name y ∘ r) (name y ∘ w)
  intro i j
  have vi : Anchor.Interval (m+1) y (r i) (w i) := hw i
  have vj : Anchor.Interval (m+1) y (r j) (w j) := hw j
  have no : ¬Anchor.hidden (m+1) y (f (pair y (r i))) := fail i
  simp only [Function.comp_apply]
  rw [selected _ (valid i) _ vj.1.1.1,selected _ (valid i) _ vj.2.1.1.1,
    propext (Anchor.equal_cols vj no)]
  have e := Anchor.contrast vj vi.1 vi.2.2.2.1
  simp only [distinct.eq_iff] at e
  rw [← e]
  ring

def tags (m : ℕ) {n : ℕ} (i : Fin n) := Nat.toBitsLE m i.val

theorem distinct {n : ℕ} (space : n≤2^m) :
    Function.Injective (tags m (n:=n)) := by
  intro i j eq
  have h := congrArg Nat.fromBitsLE eq
  simp only [tags,Nat.fromBitsLE_toBitsLE (i.isLt.trans_le space),
    Nat.fromBitsLE_toBitsLE (j.isLt.trans_le space)] at h
  exact Fin.ext h

theorem exponential (m : ℕ) (sat : x ∈ SAT.language) :
    2^m ≤ debt reply (board (m+1) x) := by
  rw [← Fintype.card_fin (2^m)]
  apply independent reply sat (tags m) (fun _ => Nat.length_toBitsLE _ _) (distinct le_rfl)
  intro i
  unfold hit reply Anchor.asks
  rw [pairSnd_pair,(lower_tag _ _).1]
  exact Anchor.open_anchor _ (by rw [List.length_cons,tags,Nat.length_toBitsLE])

theorem some_hit (f : Word → Word) (sat : x ∈ SAT.language) {n : ℕ}
    (enough : debt f (board (m+1) x)<n) (space : n≤2^m) :
    ∃ i < n, hit f (m+1) x (true::Nat.toBitsLE m i) := by
  by_contra none
  have bad (i : Fin n) : ¬hit f (m+1) x (true::tags m i) :=
    fun h => none ⟨i.val,i.isLt,h⟩
  have r := independent f sat (tags m) (fun _ => Nat.length_toBitsLE _ _) (distinct space) bad
  rw [Fintype.card_fin] at r
  exact not_lt_of_ge r enough

end
end VerifierLift.Known
