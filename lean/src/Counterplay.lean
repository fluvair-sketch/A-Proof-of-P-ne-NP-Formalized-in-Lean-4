import DoubleRail

/-! # A causal answer, after the board is published, before the next request

The observer may choose any single vertex of the current board. No old
edge incident with an answered vertex is ever changed. There is one pair
of legal full histories at each stage for ALL earlier answers at once.
-/
namespace Counterplay
open DoubleRail
open scoped Classical

abbrev Script := ℕ → Vertex

def permitted (q : Script) := ∀ i, spanOK i (q i)

def avoid : Vertex → Bool
  | .base _ => false
  | .level _ a => !a

/-- A single bit determines the route on the two fresh layers. -/
def lane (q : Script) : Route := fun i => avoid (q (i/2))

theorem off (u : Route) (t i : ℕ) (a : Bool) (h : a ≠ u i) :
    read (path u t) (.level i a) = read (ray u) (.level i a) := by
  simp [DoubleRail.read,path,ray,edge,source,h]

theorem early (u : Route) (t i : ℕ) (a : Bool) (h : i+1 < t) :
    read (path u t) (.level i a) = read (ray u) (.level i a) := by
  simp only [DoubleRail.read,ray,on_edge _ h,on_edge _ (show i<t by omega)]

/-- The ray is a specification of the accumulated answers, not a supplied
finite witness or an input oracle. -/
theorem frozen (q : Script) (hq : permitted q) (m r : ℕ) (le : m ≤ r) (b : Bool) :
    read (half (lane q) r b) (q m) = read (ray (lane q)) (q m) := by
  have lo : 2*r+1 ≤ reach r b := by unfold reach;split <;> omega
  have bound := hq m
  cases e : q m with
  | base c => exact read_base _ (by omega) _
  | level i a =>
    rw [e] at bound
    change i < 2*m+2 at bound
    by_cases prev : i+1 < reach r b
    · exact early _ _ _ _ prev
    apply off
    have eq : i/2 = m := by omega
    unfold lane
    rw [eq,e,avoid]
    cases a <;> decide

def answer (q : Script) (m : ℕ) := read (half (lane q) m false) (q m)

theorem replay (q : Script) (hq : permitted q) (m r : ℕ) (le : m ≤ r) (b : Bool) :
    read (half (lane q) r b) (q m) = answer q m :=
  (frozen q hq m r le b).trans (frozen q hq m m le_rfl false).symm

theorem correct (q : Script) (hq : permitted q) (m : ℕ) :
    parityOf (answer q m) = want (q m) := by
  rw [answer,frozen q hq _ _ le_rfl]
  exact ray_all _ _

/-- The complete pair emitted at r only depends on requests up to r. -/
theorem causal {q s : Script} {r : ℕ} (h : ∀ i ≤ r, q i = s i) (b : Bool) :
    half (lane q) r b = half (lane s) r b := by
  have hi : reach r b ≤ 2*r+2 := by unfold reach;split <;> omega
  have same (i : ℕ) (le : i < 2*r+2) : lane q i = lane s i :=
    congrArg avoid (h _ (by omega))
  unfold half path
  congr 1
  funext i a c
  by_cases old : i < reach r b
  · have e : source (lane q) i = source (lane s) i := by
      cases i
      · rfl
      · exact same _ (by omega)
    rw [edge,edge,e,same i (by omega)]
  · simp [old]

theorem past {q s : Script} {r : ℕ} (h : ∀ i ≤ r, q i = s i) : answer q r = answer s r := by
  rw [answer,answer,causal h,h _ le_rfl]

/-- The past may even disclose both previous boards; responses are causal. -/
abbrev Observer := (n : ℕ) → (Fin n → Vertex × Reading × (Bool → Board)) → {v // spanOK n v}

def pad {n : ℕ} (p : Fin n → Vertex) : Script :=
  fun i => if h : i < n then p ⟨i,h⟩ else .base hub

def history (q : Script) (i : ℕ) : Vertex × Reading × (Bool → Board) :=
  (q i,answer q i,half (lane q) i)

def ask (A : Observer) (n : ℕ) : Vertex :=
  (A n (fun i => history (pad (fun j : Fin n => ask A j.val)) i.val)).val
termination_by n

theorem adapt (A : Observer) (n : ℕ) :
    ask A n = (A n (fun i => history (ask A) i.val)).val := by
  have same (i : Fin n) :
      history (pad (fun j : Fin n => ask A j.val)) i.val = history (ask A) i.val := by
    have prev : ∀ t ≤ i.val, pad (fun j : Fin n => ask A j.val) t = ask A t := by
      intro t le;rw [pad,dite_eq_left (le.trans_lt i.isLt)]
    exact Prod.ext (prev _ le_rfl) (Prod.ext (past prev) (funext fun b => causal prev b))
  conv => lhs;rw [ask]
  rw [funext same]

theorem allowed (A : Observer) : permitted (ask A) := by
  intro n
  rw [adapt]
  exact (A _ _).property

theorem all_histories (A : Observer) (n : ℕ) (b : Bool) :
    bounded (2*n+2) (half (lane (ask A)) n b) ∧ legal b (half (lane (ask A)) n b) ∧
    ∀ m ≤ n, read (half (lane (ask A)) n b) (ask A m) = answer (ask A) m :=
  ⟨(valid _ _ _).1,(valid _ _ _).2,fun m le => replay _ (allowed A) m n le b⟩
end Counterplay
