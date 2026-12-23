import FlatEndpoint
import PairedCone

/-! Each marked bit is represented by two complementary positions.
Both positions avoid the odd parent cone and the two residue classes
of the literal children's odd-radius cones. -/
namespace KnotRoundTrip.Next.Ports
open Complexity Complexity.SAT PNP
open LivePairs LiveFork EqualReturn SixPorts
open scoped Classical
noncomputable section
abbrev Bits := List Bool

def tile (b : Bool) : Bits := [false,false,false,false,b,false,!b,false]
def pack (w : Bits) := w.flatMap tile
def slot (i : ℕ) := 8*i+4

theorem size (w : Bits) : (pack w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (tile a ++ pack w).length=_
    rw [List.length_append,ih,List.length_cons,show (tile a).length=8 from rfl];omega

theorem mass (w : Bits) : (pack w).count true=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (tile a ++ pack w).count true=_
    rw [List.count_append,ih,List.length_cons,show (tile a).count true=1 by cases a <;> rfl]
    omega

theorem digit (w : Bits) {i : ℕ} (h : i<w.length) :
    Assignment.get (pack w) (slot i)=w[i] := by
  induction w generalizing i with
  | nil => contradiction
  | cons a w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e : i<w.length := Nat.lt_of_succ_lt_succ h
      change Assignment.get (tile a ++ pack w) (slot (i+1))=w[i]
      rw [Assignment.get,List.getElem?_append_right (by
        rw [show (tile a).length=8 from rfl,slot];omega),
        show slot (i+1) - (tile a).length=slot i by
          rw [show (tile a).length=8 from rfl,slot,slot];omega]
      exact ih e

theorem local_same (u v t : Bits) (e : u.length=v.length) (j : ℕ)
    (a : j%8≠4) (b : j%8≠6) :
    (pack u ++ t)[j]?=(pack v ++ t)[j]? := by
  induction u generalizing v j with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      change ((tile x ++ pack u) ++ t)[j]?=((tile y ++ pack v) ++ t)[j]?
      rw [List.append_assoc,List.append_assoc]
      by_cases lt : j<8
      · have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=5 ∨ j=7 := by omega
        rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [List.getElem?_append_right (show (tile x).length≤j from Nat.le_of_not_gt lt),
          List.getElem?_append_right (show (tile y).length≤j from Nat.le_of_not_gt lt)]
      exact ih v (Nat.succ.inj e) (j-8) (by omega) (by omega)

theorem alternate {u v : Bits} (e : u.length=v.length) : PairedCone.Alternate (pack u) (pack v) := by
  refine ⟨by rw [size,size,e],by rw [size];omega,?_⟩
  intro j h
  simpa only [List.append_nil] using local_same u v [] e j (by omega) (by omega)

open BalancedBlock (pairs)
private theorem cut (l : Bits) (c : Bool) (s : Bits) (a b : Bool) :
    pairs (l ++ (c :: s)) a b = pairs (l ++ [c]) a b + pairs (c :: s) a b := by
  have eq : (l ++ (c :: s)).zip (l ++ (c :: s)).tail =
      (l ++ [c]).zip (l ++ [c]).tail ++ (c :: s).zip (c :: s).tail := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      cases l with
      | nil => rfl
      | cons v l => exact congrArg (List.cons (u,v)) ih
  unfold pairs;rw [eq,List.count_append]

theorem tile_pairs (l r : Bits) (x a b : Bool) :
    pairs (l ++ (tile x ++ r)) a b =
      pairs (l ++ [false]) a b + (pairs (tile false) a b + pairs (false :: r) a b) := by
  have same : pairs (tile x) a b=pairs (tile false) a b := by
    cases a <;> cases b <;> cases x <;> rfl
  rw [←same]
  unfold tile
  simp only [List.cons_append,List.nil_append]
  rw [cut]
  exact congrArg (Nat.add _) (cut [false,false,false,false,x,false,!x] false r a b)

theorem framed {u v : Bits} (e : u.length=v.length) (l r : Bits) :
    stats (l ++ pack u ++ r)=stats (l ++ pack v ++ r) := by
  refine Prod.ext (by simp [stats,size,e]) (Prod.ext (by simp [stats,List.count_append,mass,e]) ?_)
  funext a b
  change pairs (l ++ pack u ++ r) a b = pairs (l ++ pack v ++ r) a b
  induction u generalizing v l with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons y v =>
      have rest : pairs (false::(pack u ++ r)) a b=pairs (false::(pack v ++ r)) a b :=
        ih (Nat.succ.inj e) [false]
      have recode (c : Bool) (t : Bits) : pack (c::t)=tile c++pack t := rfl
      simp only [recode,List.append_assoc,tile_pairs,rest]

theorem smooth {u v : Bits} (e : u.length=v.length) (x : Bits) :
    Physical (x,pack u) (x,pack v) := by
  have parent := framed e [] []
  simp only [List.nil_append,List.append_nil] at parent
  exact Prod.ext rfl (Prod.ext parent (funext fun b => framed e [] [b]))

end
end KnotRoundTrip.Next.Ports
