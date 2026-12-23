import ReverseFold

/-! # Reverse constraints on the *original* reader, not a new gate budget -/
namespace SolverImage
open PNP
open PNP.PrefixLanguage (Word Live)
open PNP.Transfer (Reader Correct)
open Complexity.SAT.ThreeSAT (Witness witness_length_le)

/-- Every nonempty fiber has a representative for the zero-first policy,
regardless of whether the underlying selection is efficient. -/
theorem has_back {x p : Word} (live : Live x p) : ∃ w, Back x w p := by
  have le : p.length ≤ x.length+1 := by
    obtain ⟨w,h,hp⟩ := live
    exact hp.length_le.trans (witness_length_le _ _ h)
  generalize eq : x.length + 1 - p.length = n
  induction n generalizing p with
  | zero =>
    obtain ⟨w,hw,pre⟩ := live
    have h := witness_length_le x w hw
    have plen : p.length = x.length+1 := by omega
    have pw : p=w := common_prefix pre (List.prefix_refl _) (by have := pre.length_le;omega)
    subst w
    obtain ⟨a,b⟩ := (no_children_iff hw).mpr plen
    exact ⟨p, .stop hw a b⟩
  | succ n ih =>
    have room : p.length < x.length+1 := by omega
    have go (b : Bool) (hb : Live x (p ++ [b])) : ∃ w, Back x w (p ++ [b]) := by
      exact ih hb (by simp only [List.length_append,List.length_singleton];omega)
        (by simp only [List.length_append,List.length_singleton];omega)
    by_cases h : Live x (p ++ [false])
    · obtain ⟨w,hb⟩ := go false h
      exact ⟨w,.zero hb⟩
    · obtain ⟨w,hb⟩ := go true ((children live room).resolve_left h)
      exact ⟨w,.one hb h⟩

theorem live_iff_back (x p : Word) : Live x p ↔ ∃ w, Back x w p :=
  ⟨has_back,fun ⟨_,h⟩ => h.live⟩

/-- Compare two adjacent selected images at a genuine right-side record. -/
theorem survives {x p w : Word} (child : Back x w (p ++ [true])) :
    w ∈ image x p.length ↔ ¬ Live x (p ++ [false]) := by
  have room : p.length < x.length+1 := by
    have h := child.prefix_of.length_le
    rw [List.length_append,child.full.2] at h
    exact h
  rw [fold x w p.length room]
  refine ⟨fun h live => h.2 ⟨p,rfl,child.prefix_of,live⟩,fun dead =>
    ⟨⟨_,by simp,child⟩,?_⟩⟩
  rintro ⟨q,len,pre,left⟩
  have eq := common_prefix pre child.prefix_of (by simp [len])
  have eqp : q=p := List.append_cancel_right eq
  exact dead (eqp ▸ left)

/-- The same raw reader's answer determines whether the right-hand record
is deleted, not whether that record was ever legal. -/
theorem right_reader {r : Reader} (hr : Correct r) {x p w : Word}
    (child : Back x w (p ++ [true])) :
    r.answers x (p ++ [false]) = true ↔ w ∉ image x p.length := by
  rw [hr]
  exact not_not.symm.trans (not_congr (survives child)).symm

def key (k : ℕ) (x p : Word) := TriangleSimulation.signature k (Complexity.pair x p)

/-- Both completed records are legally selectable below their right child.
It is the inverse-image test at their parents that conflicts. -/
def Clash (k : ℕ) : Prop :=
  ∃ x p w y q z : Word,
    Back x w (p ++ [true]) ∧ Back y z (q ++ [true]) ∧
    key k x (p ++ [false]) = key k y (q ++ [false]) ∧
    w ∈ image x p.length ∧ z ∉ image y q.length

theorem excludes {r : Reader} (hr : Correct r) : ¬ Clash r.level := by
  rintro ⟨x,p,w,y,q,z,hx,hy,same,kept,erased⟩
  have eq := congrArg r.decode same
  have dead := (survives hx).mp kept
  have yes := (right_reader hr hy).mpr erased
  exact dead ((hr _ _).mp (eq.trans yes))

theorem reverse_sufficient (h : ∀ k, Clash k) : ArithmeticTransfer.SourceTransfer := by
  apply ArithmeticTransfer.source_iff_no_supply.mpr
  rintro ⟨s⟩
  exact excludes s.correct (h _)

/-- No gate cap is imposed. This is an exact criterion, as opposed to
the more restrictive sufficient right-record clash above. -/
def ShadowSplit (k : ℕ) := ∃ x p y q : Word,
  key k x p = key k y q ∧ (∃ w, Back x w p) ∧ ¬ ∃ w, Back y w q

theorem level_iff (k : ℕ) :
    ShadowSplit k ↔ ¬ ∃ r : Reader, r.level = k ∧ Correct r := by
  constructor
  · rintro ⟨x,p,y,q,e,⟨w,h⟩,none⟩ ⟨r,rfl,hr⟩
    have eq := congrArg r.decode e
    have hy := (hr y q).mp (eq.symm.trans ((hr x p).mpr h.live))
    exact none (has_back hy)
  · intro impossible
    classical
    by_contra clean
    let seen (s : List Nat) := ∃ x p : Word, key k x p = s ∧ ∃ w, Back x w p
    let r : Reader := ⟨k,fun s => decide (seen s)⟩
    apply impossible
    refine ⟨r,rfl,?_⟩
    intro y q
    change decide (seen (key k y q)) = true ↔ Live y q
    rw [decide_eq_true_eq,live_iff_back]
    constructor
    · rintro ⟨x,p,same,h⟩
      exact Classical.byContradiction (fun none => clean ⟨x,p,y,q,same,h,none⟩)
    · exact fun h => ⟨y,q,rfl,h⟩

theorem r1_shadow : ArithmeticTransfer.SourceTransfer ↔ ∀ k, ShadowSplit k := by
  rw [ArithmeticTransfer.source_iff_no_supply,Weaving.supply_iff_reader]
  constructor
  · intro h k
    exact (level_iff k).mpr fun ⟨r,_,hr⟩ => h ⟨r,hr⟩
  · rintro h ⟨r,hr⟩
    exact (level_iff _).mp (h r.level) ⟨r,rfl,hr⟩
end SolverImage
