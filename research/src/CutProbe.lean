import CutCoordinates

/-!
An arbitrary exact adaptive bit-probe process. Internal computation
and stored history are free. An index can be chosen using the entire
previous state. A returned bit includes end-of-input information.
An event is a transition in a history, not a fixed time or tape site.
-/
namespace Elevator.Horizontal
open Complexity Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {h : Bits}
abbrev Controller (S : Type) := S → Bool ⊕ (ℕ × (Option Bool → S))

inductive Run {S : Type} (P : Controller S) (w : Bits) : S → List ℕ → Bool → Prop
  | done {x b} : P x=Sum.inl b → Run P w x [] b
  | ask {x i r t b} : P x=Sum.inr (i,r) → Run P w (r (w[i]?)) t b → Run P w x (i::t) b

variable {S : Type} {P : Controller S} {start : S} {u : Data n} {t : List ℕ} {b : Bool}
def exactOn (P : Controller S) (start : S) (h : Bits) (n : ℕ) :=
  ∀ y : Env n, ∀ log answer, Run P (rawWord h y) start log answer →
    (answer=true ↔ sameData y)

theorem replay {w v : Bits} (a : Run P w start t b)
    (agree : ∀ j∈t, w[j]?=v[j]?) : Run P v start t b := by
  induction a with
  | done stop => exact .done stop
  | @ask x i r l b read step ih =>
    apply Run.ask read
    rw [← agree i List.mem_cons_self]
    exact ih (fun j m => agree j (List.mem_cons_of_mem _ m))

theorem certified (right : exactOn P start h n)
    (a : Run P (rawWord h (uniform u)) start t b) : certifies h u t.toFinset := by
  have yes := (right _ _ _ a).mpr (show sameData (uniform u) from rfl)
  intro y seen
  have same := replay (v:=rawWord h y) a (fun j q => seen j (List.mem_toFinset.mpr q))
  exact (right _ _ _ same).mp yes

theorem cost (right : exactOn P start h n) (a : Run P (rawWord h (uniform u)) start t b) :
    2*n ≤ t.toFinset.card ∧ 2*n≤t.length := by
  have e := min_probes (certified right a)
  exact ⟨e,e.trans (List.toFinset_card_le _)⟩

def visits (h : Bits) (t : List ℕ) (p : Coord n) (k : ℕ) :=
  ∃ j, t[k]?=some j ∧ owner h n j=some p
def floorCut (h : Bits) (t : List ℕ) (p : Coord n) (k : ℕ) :=
  visits h t p k ∧ ∀ i<k, ¬visits h t p i

theorem disjoint {p q : Coord n} {j : ℕ} (a : floorCut h t p j)
    (b : floorCut h t q j) : p=q := by
  obtain ⟨i,d,f⟩ := a.1
  obtain ⟨k,e,g⟩ := b.1
  have eq : i=k := Option.some.inj (d.symm.trans e)
  subst k
  exact Option.some.inj (f.symm.trans g)

theorem transversal (right : exactOn P start h n)
    (a : Run P (rawWord h (uniform u)) start t b) (p : Coord n) :
    ∃! k, floorCut h t p k := by
  obtain ⟨j,m,o⟩ := (dual _ _ _).mp (certified right a) p
  obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp m)
  have ex : ∃ k, visits h t p k := ⟨k,j,e,o⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun i lt => Nat.find_min ex lt⟩,?_⟩
  rintro i ⟨s,q⟩
  exact le_antisymm (le_of_not_gt (fun gt => q _ gt (Nat.find_spec ex))) (Nat.find_min' ex s)

/-- If the process did avoid a chosen vertical ambiguity, it would
produce the literal same history and reply on the opposite instance. -/
theorem bypass (a : Run P (rawWord h (uniform u)) start t b)
    {p : Coord n} (miss : ∀ j∈t, owner h n j≠some p) :
    Run P (rawWord h (twin (uniform u) p)) start t b ∧ ¬sameData (twin (uniform u) p) :=
  ⟨replay a (fun j m => Classical.byContradiction fun e =>
    miss j m ((altered _ _ _ _).mp e)),opposite _ _⟩

theorem tight {L : Language} (law : family h L n) (u : Data n) :
    ∃ J : Finset ℕ, certifies h u J ∧ J.card=2*n := by
  have position (p : Coord n) : ∃ j, owner h n j=some p := by
    let y := twin (uniform u) p
    have yes : rawWord h (uniform u)∈L := (law _ _).mpr rfl
    have no : rawWord h y∉L := mt (law _ _).mp (opposite u p)
    by_contra! none
    have eq : rawWord h (uniform u)=rawWord h y :=
      List.ext_getElem? fun j => Classical.byContradiction fun e =>
        none j ((altered _ _ _ _).mp e)
    exact no (eq ▸ yes)
  choose j ok using position
  let J := (Finset.univ : Finset (Coord n)).image j
  have e := (dual h u J).mpr (fun p => ⟨_,mem_image.mpr ⟨p,mem_univ _,rfl⟩,ok p⟩)
  exact ⟨J,e,le_antisymm (by
    have c := Finset.card_image_le (f:=j) (s:=Finset.univ)
    simpa only [Coord,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using c)
      (min_probes e)⟩

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.cost
#print axioms Elevator.Horizontal.transversal
#print axioms Elevator.Horizontal.bypass
#print axioms Elevator.Horizontal.tight
