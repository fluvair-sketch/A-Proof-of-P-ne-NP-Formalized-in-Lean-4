import Bridge

/-! # Alternating relative orientations on one real witness

At a finite stage the two observed names stay fixed. The length of an
actual arc between them alternates in parity as the parent moves forward
down one actual verifying word. This conclusion needs a hard point; it
is not deduced from clock collisions or a defect in a single solver.
-/
namespace Ribbon
open PNP LivePairs LiveFork Book Observation Routes QuotientWalk Track Orbit
open scoped Classical
noncomputable section

def board {n : ℕ} (t : Thread n) (i : Fin (n+1)) := child (t.parent i) false

def Arcs {n : ℕ} (t : Thread n) (k : ℕ) (w : Fin (n+1) → List Bool) :=
  (∀ i j b, panel k (startAt (board t i) b) = panel k (startAt (board t j) b)) ∧
  (∀ i, Phys (startAt (board t i) false) (w i) (startAt (board t i) true)) ∧
  (∀ i, k < (w i).length) ∧
  (∀ i, (w i).length%2 = 1 ↔ t.bit i = false) ∧
  ∀ i : Fin n, (w i.castSucc).length%2 ≠ (w i.succ).length%2

private theorem many {n : ℕ} (t : Thread n) (i : Fin (n+1)) : i.val ≤ t.time i := by
  have below (k : ℕ) (hk : k < n+1) : k ≤ t.time ⟨k,hk⟩ := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have le : k < n+1 := by omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih le)
        (t.increasing (show (⟨k,le⟩ : Fin (n+1)) < ⟨k+1,hk⟩ from Nat.lt_succ_self _)))
  exact below _ i.isLt

theorem make {z : OnePoint.Point} (land : Landing z z) (k m : ℕ) :
    ∃ n, ∃ t : Thread n, ∃ w, m ≤ n ∧ Arcs t k w ∧ ∀ i, Close k (t.parent i) z := by
  obtain ⟨j,start⟩ := start_level k
  obtain ⟨n,t,p,len,_,all⟩ := Dictionary.children land (max j k) (max m k)
  have large : k ≤ t.x.length+1 := by
    have h := many t (Fin.last n)
    have inside := t.inside (Fin.last n)
    have cap := Complexity.SAT.ThreeSAT.witness_length_le _ _ t.accepted
    rw [Fin.val_last] at h
    omega
  have capOK (i) : k ≤ cap (board t i) := large
  have addresses (i l : Fin (n+1)) (b : Bool) :
      panel k (startAt (board t i) b) = panel k (startAt (board t l) b) := by
    have eq := ((all i).2.2 false).trans ((all l).2.2 false).symm
    exact Prod.ext (start _ _ (lower (le_max_left _ _) eq) b)
      (StartWindow.match_scan (capOK _) (capOK _) b)
  have paths (i : Fin (n+1)) : ∃ w, Phys (startAt (board t i) false) w (startAt (board t i) true) ∧
      k < w.length ∧ (w.length%2=1 ↔ t.bit i=false) := by
    have yn : yes (board t i) ↔ false = t.bit i := (t.forced i).2 false
    have h := capOK i
    cases e : t.bit i with
    | false =>
      obtain ⟨w,path,o,l⟩ := Routes.odd (yn.mpr e.symm)
      exact ⟨w,path,by omega,iff_of_true o rfl⟩
    | true =>
      obtain ⟨w,path,o,l⟩ := Routes.even (q:=board t i) (fun a => Bool.false_ne_true ((yn.mp a).trans e))
      exact ⟨w,path,by omega,iff_of_false (by omega) (by decide)⟩
  choose w route enough phase using paths
  have alt (i : Fin n) : (w i.castSucc).length%2 ≠ (w i.succ).length%2 := by
    intro eq
    have f := phase i.castSucc
    rw [eq,phase i.succ] at f
    exact t.changes i ((by decide : ∀ a b : Bool, (b=false ↔ a=false) → a=b) _ _ f)
  exact ⟨n,t,w,by omega,⟨addresses,route,enough,phase,alt⟩,
    fun i r hr => (all i).1 r (hr.trans (le_max_right _ _))⟩

theorem join_two {n : ℕ} {t : Thread n} {k : ℕ} {w} (a : Arcs t k w) (i : Fin n) :
    ∃ v, Walk machine (panel k) v (w i.castSucc ++ (w i.succ).reverse) v ∧
      (w i.castSucc ++ (w i.succ).reverse).length % 2 = 1 := by
  have f := Routes.project (a.2.1 i.castSucc) (panel k)
  have g := Routes.project (a.2.1 i.succ) (panel k)
  rw [a.1 i.castSucc i.succ false,a.1 i.castSucc i.succ true] at f
  refine ⟨_,join f (reverse g),?_⟩
  have ne := a.2.2.2.2 i
  rw [List.length_append,List.length_reverse]
  omega

theorem iff_ribbon : ArithmeticTransfer.SourceTransfer ↔
    ∃ z : OnePoint.Point, ∀ k m : ℕ,
    ∃ n, ∃ t : Thread n, ∃ w, m ≤ n ∧ Arcs t k w ∧ ∀ i, Close k (t.parent i) z := by
  constructor
  · intro h
    obtain ⟨z,a⟩ := Dictionary.recurrent.mp h
    exact ⟨z,make a⟩
  · rintro ⟨_,all⟩
    apply Bridge.panel_iff.mpr
    intro k
    obtain ⟨n,t,w,pos,a,_⟩ := all k 1
    obtain ⟨v,p,h⟩ := join_two a ⟨0,pos⟩
    exact ⟨v,_,p,h⟩
end
end Ribbon
