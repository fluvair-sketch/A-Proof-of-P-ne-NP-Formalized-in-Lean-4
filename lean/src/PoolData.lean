import ActualGap

/-! Fixed-width search. The observer gets the original packed query and
all candidates together, before the choice of a slot to discard. -/
namespace SecondExchange
open CheckedMenu LivePairs FixedTests Complexity PNP.TriangleSimulation
open scoped Classical
noncomputable section

abbrev Pool (m : ℕ) := Fin m → List Bool
abbrev Slot (m : ℕ) := Option (Fin m)
abbrev Board (m : ℕ) := Slot m → List Bool
abbrev Policy (m : ℕ) := List ℕ → Slot m
variable {m : ℕ}

def code : (n : ℕ) → Pool n → List Bool
  | 0, _ => []
  | n+1, p => pair (p 0) (code n (fun i => p i.succ))

def join (p : Pool m) (z : List Bool) : Board m
  | none => z
  | some i => p i

def wire (x : List Bool) (a : Board m) : List Bool :=
  pair x (pair (a none) (code m (fun i => a (some i))))

def obs (k : ℕ) (x : List Bool) (a : Board m) := signature k (wire x a)

def trim (k : ℕ) (d : Policy m) (x : List Bool) (p : Pool m) (z : List Bool) : Pool m :=
  fun i => if d (obs k x (join p z)) = some i then z else p i

def sweep (k : ℕ) (d : Policy m) (x : List Bool) (p : Pool m) :
    List (Fin m) → Pool m
  | [] => fun i => p i ++ [false]
  | j :: js => trim k d x (sweep k d x p js) (p j ++ [true])

def layer (k : ℕ) (d : Policy m) (x : List Bool) (p : Pool m) :=
  sweep k d x p (List.finRange m)

def initialPool (m : ℕ) (x : List Bool) : Pool m := fun _ => pairSnd x
def depth (x : List Bool) := (pairFst x).length + 1 - (pairSnd x).length
def result (k : ℕ) (d : Policy m) (x : List Bool) : Pool m :=
  (layer k d x)^[depth x] (initialPool m x)

def Below (q : Query) (n : ℕ) (p : List Bool) := q.2 <+: p ∧ p.length = n
def Legal (q : Query) (a : Board m) :=
  ∃ n ≤ q.1.length + 1, ∀ i, Below q n (a i)
def sole (q : Query) (a : Board m) (i : Slot m) :=
  ∀ j, yes (q.1, a j) ↔ j = i

def Safe (k : ℕ) (d : Policy m) (q : Query) :=
  ∀ a : Board m, Legal q a → ¬sole q a (d (obs k (packed q) a))

end
end SecondExchange
