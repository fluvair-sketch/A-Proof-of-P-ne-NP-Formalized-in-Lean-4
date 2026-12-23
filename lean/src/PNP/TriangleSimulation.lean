import Std

/-!
# Finite triangular observations

One binary table, used at every layer, simulates a radius-one rule in two
layers. The rows are finite: a row of width `n` after `s` layers has exactly
`n + s` input sites. There are no boundary values to guess during evaluation.

The observation at level `k` uses *all* tables on `Fin m` and all five-symbol
initializations, for `1 ≤ m,d ≤ k`. The finite list is independent of the word.
A clocked local rule yields a single component and a fixed decoder. Separate
sections state the obligations for a concrete machine compiler and bound the
number of table products in a stored-row evaluation.
-/

namespace PNP.TriangleSimulation

variable {A B Q : Type}

/-- Iteration with the first step exposed. -/
def orbit (f : A → A) : Nat → A → A
  | 0, a => a
  | t + 1, a => orbit f t (f a)

abbrev Row (A : Type) (n : Nat) := Fin n → A

/-- Adjacent ordered products, all taken from the same old row. -/
def merge (op : A → A → A) {n : Nat} (r : Row A (n + 1)) : Row A n :=
  fun i => op (r i.castSucc) (r i.succ)

/-- `n` is the width left over, not the width of the bottom row. -/
def shrink (op : A → A → A) (n : Nat) : (s : Nat) → Row A (n + s) → Row A n
  | 0, r => r
  | s + 1, r => shrink op n s (merge op r)

/-- The `n` consecutive sites starting at integer coordinate `left`. -/
def window (n : Nat) (x : Int → A) (left : Int) : Row A n :=
  fun i => x (left + (i.val : Int))

/-- The only input read by this expression is the window `[-R,R]`. -/
def apex (op : A → A → A) (R : Nat) (x : Int → A) : A :=
  shrink op 1 (2 * R) (window (1 + 2 * R) x (-(R : Int))) 0

theorem apex_congr (op : A → A → A) (R : Nat) {x y : Int → A}
    (h : ∀ p : Int, -(R : Int) ≤ p → p ≤ (R : Int) → x p = y p) :
    apex op R x = apex op R y := by
  have hw : window (1 + 2 * R) x (-(R : Int)) =
      window (1 + 2 * R) y (-(R : Int)) := by
    funext j
    have hj := j.isLt
    unfold window
    apply h <;> omega
  unfold apex
  rw [hw]

abbrev Rule (Q : Type) := Q → Q → Q → Q

def step (F : Rule Q) (x : Int → Q) (p : Int) : Q :=
  F (x (p - 1)) (x p) (x (p + 1))

/-- Distinct tags separate the even and odd layers. -/
inductive Tile (Q : Type) where
  | cell : Q → Tile Q
  | pair : Q → Q → Tile Q
  deriving DecidableEq

def cells (x : Int → Q) : Int → Tile Q := fun i => .cell (x i)

/-- Totalization: mixed tags return the left tile, and in the pair/pair
case we keep the middle entry of the left pair. On actual odd layers the
middle entries coincide. No algebraic laws are required. -/
def product (F : Rule Q) : Tile Q → Tile Q → Tile Q
  | .cell a, .cell b => .pair a b
  | .pair a b, .pair _ c => .cell (F a b c)
  | u, _ => u

theorem two_layers (F : Rule Q) (n : Nat) (x : Int → Q) (left : Int) :
    merge (product F) (merge (product F) (window (n + 2) (cells x) left)) =
      window n (cells (step F x)) (left + 1) := by
  funext j
  change Tile.cell (F (x (left + (j.val : Int)))
      (x (left + ((j.val + 1 : Nat) : Int)))
      (x (left + ((j.val + 1 + 1 : Nat) : Int)))) =
    Tile.cell (F (x (left + 1 + (j.val : Int) - 1))
      (x (left + 1 + (j.val : Int))) (x (left + 1 + (j.val : Int) + 1)))
  have h₀ : left + (j.val : Int) = left + 1 + (j.val : Int) - 1 := by omega
  have h₁ : left + ((j.val + 1 : Nat) : Int) = left + 1 + (j.val : Int) := by omega
  have h₂ : left + ((j.val + 1 + 1 : Nat) : Int) =
      left + 1 + (j.val : Int) + 1 := by omega
  rw [h₀, h₁, h₂]

/-- Starting at `left`, after `2*t` products the interval loses `t` sites
on each side. In particular take `left = -R` and `n = 1 + 2*(R-t)` for
any `t ≤ R`. This is equality of the entire remaining row. -/
theorem even_rows (F : Rule Q) (n t : Nat) (x : Int → Q) (left : Int) :
    shrink (product F) n (2 * t) (window (n + 2 * t) (cells x) left) =
      window n (cells (orbit (step F) t x)) (left + (t : Int)) := by
  induction t generalizing x left with
  | zero =>
    rw [show left + ((0 : Nat) : Int) = left by omega]
    rfl
  | succ t ih =>
    change shrink (product F) n (2 * t)
        (merge (product F) (merge (product F)
          (window ((n + 2 * t) + 2) (cells x) left))) =
      window n (cells (orbit (step F) t (step F x))) (left + ((t + 1 : Nat) : Int))
    rw [two_layers, ih]
    rw [show left + 1 + (t : Int) = left + ((t + 1 : Nat) : Int) by omega]

theorem apex_correct (F : Rule Q) (R : Nat) (x : Int → Q) :
    apex (product F) R (cells x) = Tile.cell (orbit (step F) R x 0) := by
  unfold apex
  rw [even_rows]
  simp [window, cells]
  rw [show -(R : Int) + (R : Int) = 0 by omega]

/-- A direct domain-of-dependence statement for the local evolution. -/
theorem center_congr (F : Rule Q) (R : Nat) {x y : Int → Q}
    (h : ∀ p : Int, -(R : Int) ≤ p → p ≤ (R : Int) → x p = y p) :
    orbit (step F) R x 0 = orbit (step F) R y 0 := by
  have he := apex_congr (product F) R (x := cells x) (y := cells y)
    (fun p lo hi => congrArg Tile.cell (h p lo hi))
  rw [apex_correct, apex_correct] at he
  exact Tile.cell.inj he

/-- Relabelling is compatible with *parallel* evaluation. This will let us
use an ordinary numbered table instead of a table over the tagged alphabet. -/
theorem shrink_map (op : A → A → A) (op' : B → B → B) (e : A → B)
    (h : ∀ a b, op' (e a) (e b) = e (op a b))
    (n s : Nat) (r : Row A (n + s)) :
    shrink op' n s (fun i => e (r i)) = fun i => e (shrink op n s r i) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hm : merge op' (n := n + s) (fun i => e (r i)) =
        fun i => e (merge op r i) := by
      funext i
      exact h _ _
    exact (congrArg (shrink op' n s) hm).trans (ih (merge op r))

theorem apex_map (op : A → A → A) (op' : B → B → B) (e : A → B)
    (h : ∀ a b, op' (e a) (e b) = e (op a b)) (R : Nat) (x : Int → A) :
    apex op' R (fun i => e (x i)) = e (apex op R x) := by
  exact congrFun (shrink_map op op' e h 1 (2 * R)
    (window (1 + 2 * R) x (-(R : Int)))) 0

/-! ## The actual finite observations -/

abbrev Word := List Bool

/-- Symbols `0,1,2,3,4` are zero, one, left blank, origin and right blank.
The word here is the public encoding including the marked position. -/
def symbolAt (w : Word) : Int → Fin 5
  | .negSucc _ => 2
  | .ofNat 0 => 3
  | .ofNat (i + 1) =>
    match w[i]? with
    | some false => 0
    | some true => 1
    | none => 4

def initial (seed : Fin 5 → A) (w : Word) : Int → A :=
  fun p => seed (symbolAt w p)

def radius (d : Nat) (w : Word) : Nat := (w.length + 2) ^ d

structure BinaryTable (m : Nat) where
  op : Fin m → Fin m → Fin m
  seed : Fin 5 → Fin m

structure Probe where
  degree : Nat
  size : Nat
  table : BinaryTable size

def Probe.answer (c : Probe) (w : Word) : Nat :=
  (apex c.table.op (radius c.degree w) (initial c.table.seed w)).val

/-- Enumerate the finite domains and their function spaces constructively. -/
private def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (indices n).map Fin.succ

private theorem indices_complete (n : Nat) : ∀ i : Fin n, i ∈ indices n := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact List.mem_cons.mpr (.inl rfl)
    | succ j =>
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr
        ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, ih _, rfl⟩))

private def prepend (a : A) {n : Nat} (tail : Fin n → A) : Fin (n + 1) → A
  | ⟨0, _⟩ => a
  | ⟨i + 1, h⟩ => tail ⟨i, Nat.lt_of_succ_lt_succ h⟩

private def mapsFrom (pool : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => pool.flatMap fun a => (mapsFrom pool n).map (prepend a)

private theorem mapsFrom_complete {pool : List A} (full : ∀ a, a ∈ pool) (n : Nat) :
    ∀ f : Fin n → A, f ∈ mapsFrom pool n := by
  induction n with
  | zero =>
    intro f
    rw [mapsFrom, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro f
    rw [mapsFrom]
    refine List.mem_flatMap.mpr ⟨f 0, full _, ?_⟩
    refine List.mem_map.mpr ⟨fun i : Fin n => f i.succ, ih _, ?_⟩
    funext i
    rcases i with ⟨j, hj⟩
    cases j <;> rfl

/-- All binary operations and, independently, all five initial values. -/
def tables (m : Nat) : List (BinaryTable m) :=
  (mapsFrom (mapsFrom (indices m) m) m).flatMap fun op =>
    (mapsFrom (indices m) 5).map fun seed => ⟨op, seed⟩

theorem tables_complete {m : Nat} (T : BinaryTable m) : T ∈ tables m := by
  rcases T with ⟨op, seed⟩
  unfold tables
  exact List.mem_flatMap.mpr
    ⟨op, mapsFrom_complete (mapsFrom_complete (indices_complete m) m) m _,
     List.mem_map.mpr ⟨seed, mapsFrom_complete (indices_complete m) 5 _, rfl⟩⟩

private def positiveRange (k : Nat) := (List.range k).map Nat.succ

private theorem mem_positiveRange {k i : Nat} :
    i ∈ positiveRange k ↔ 0 < i ∧ i ≤ k := by
  unfold positiveRange
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_lt_succ _, List.mem_range.mp hj⟩
  · intro h
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl _ h.1)
    | succ j => exact List.mem_map.mpr ⟨j, List.mem_range.mpr h.2, rfl⟩

def inventory (k : Nat) : List Probe :=
  (positiveRange k).flatMap fun d =>
    (positiveRange k).flatMap fun m =>
      (tables m).map fun T => ⟨d, m, T⟩

theorem mem_inventory {k : Nat} {c : Probe} :
    c ∈ inventory k ↔ (0 < c.degree ∧ c.degree ≤ k) ∧ (0 < c.size ∧ c.size ≤ k) := by
  unfold inventory
  constructor
  · intro h
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
    obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp h
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp h
    exact ⟨mem_positiveRange.mp hd, mem_positiveRange.mp hm⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨c.degree, mem_positiveRange.mpr h.1,
      List.mem_flatMap.mpr ⟨c.size, mem_positiveRange.mpr h.2,
        List.mem_map.mpr ⟨c.table, tables_complete _, rfl⟩⟩⟩

private def report (cs : List Probe) (w : Word) := cs.map fun c => c.answer w

def signature (k : Nat) (w : Word) : List Nat := report (inventory k) w

/-- An explicit word-independent alphabet, allowing unused reports. -/
private def reports : List Probe → List (List Nat)
  | [] => [[]]
  | c :: cs => (List.range c.size).flatMap fun a => (reports cs).map (List.cons a)

private theorem report_mem (cs : List Probe) (w : Word) : report cs w ∈ reports cs := by
  induction cs with
  | nil => exact List.mem_cons.mpr (.inl rfl)
  | cons c cs ih =>
    have ha : c.answer w < c.size :=
      (apex c.table.op (radius c.degree w) (initial c.table.seed w)).isLt
    rw [reports]
    exact List.mem_flatMap.mpr ⟨c.answer w, List.mem_range.mpr ha,
      List.mem_map.mpr ⟨report cs w, ih, rfl⟩⟩

theorem signature_finite (k : Nat) :
    ∃ alphabet : List (List Nat), ∀ w, signature k w ∈ alphabet :=
  ⟨reports (inventory k), report_mem (inventory k)⟩

/-- A specified component can be projected by a fixed position in the list.
There is no search over words and no need to compare function tables. -/
private theorem projection (c : Probe) (cs : List Probe) :
    c ∈ cs → ∃ pick : List Nat → Nat, ∀ w, pick (report cs w) = c.answer w := by
  induction cs with
  | nil => intro h; cases h
  | cons a cs ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · subst a
      exact ⟨fun r => r.headD 0, fun _ => rfl⟩
    · obtain ⟨pick, hp⟩ := ih h
      exact ⟨fun r => pick r.tail, fun w => hp w⟩

theorem signature_component {k : Nat} {c : Probe} (h : c ∈ inventory k) :
    ∃ pick : List Nat → Nat, ∀ w, pick (signature k w) = c.answer w :=
  projection c (inventory k) h

private theorem report_restrict (cs ds : List Probe) :
    (∀ c ∈ cs, c ∈ ds) →
    ∃ project : List Nat → List Nat, ∀ w, project (report ds w) = report cs w := by
  induction cs with
  | nil => exact fun _ => ⟨fun _ => [], fun _ => rfl⟩
  | cons c cs ih =>
    intro h
    obtain ⟨pick, hp⟩ := projection c ds (h c (List.mem_cons.mpr (.inl rfl)))
    obtain ⟨rest, hr⟩ := ih (fun a ha => h a (List.mem_cons.mpr (.inr ha)))
    refine ⟨fun r => pick r :: rest r, ?_⟩
    intro w
    change pick (report ds w) :: rest (report ds w) = _
    rw [hp, hr]
    <;> rfl

theorem signature_refines {k l : Nat} (h : k ≤ l) :
    ∃ project : List Nat → List Nat, ∀ w, project (signature l w) = signature k w := by
  apply report_restrict (inventory k) (inventory l)
  intro c hc
  obtain ⟨⟨hd, hd'⟩, ⟨hm, hm'⟩⟩ := mem_inventory.mp hc
  exact mem_inventory.mpr ⟨⟨hd, Nat.le_trans hd' h⟩, ⟨hm, Nat.le_trans hm' h⟩⟩

/-- The decoder is fixed on *all* marked words, not chosen per input. -/
def CapturedAt (k : Nat) (test : Word → Bool) : Prop :=
  ∃ decode : List Nat → Bool, ∀ w, decode (signature k w) = test w

theorem CapturedAt.mono {k l : Nat} {test : Word → Bool}
    (cap : CapturedAt k test) (h : k ≤ l) : CapturedAt l test := by
  obtain ⟨decode, hd⟩ := cap
  obtain ⟨project, hp⟩ := signature_refines h
  exact ⟨fun r => decode (project r), fun w => (congrArg decode (hp w)).trans (hd w)⟩

theorem CapturedAt.constant_on_types {k : Nat} {test : Word → Bool}
    (cap : CapturedAt k test) {u v : Word} (h : signature k u = signature k v) :
    test u = test v := by
  obtain ⟨decode, hd⟩ := cap
  exact (hd u).symm.trans ((congrArg decode h).trans (hd v))

/-! ## From a finite local rule to one of the probes -/

/-- Number elements by occurrences in a finite cover. No distinctness of the
list is needed, and every number has a decoding by `List.get`. -/
private def locate [DecidableEq A] : (xs : List A) → (a : A) → a ∈ xs → Fin xs.length
  | [], _, h => nomatch h
  | b :: bs, a, h =>
    if eq : a = b then ⟨0, Nat.zero_lt_succ _⟩
    else (locate bs a ((List.mem_cons.mp h).resolve_left eq)).succ

private theorem get_locate [DecidableEq A] (xs : List A) (a : A) (h : a ∈ xs) :
    xs.get (locate xs a h) = a := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    rw [locate]
    split
    · rename_i eq
      exact eq.symm
    · rename_i ne
      exact ih ((List.mem_cons.mp h).resolve_left ne)

/-- Transport an arbitrary finite operation to an actual numbered component
of the report. The observation does not include its own decoder. -/
theorem capture_table [DecidableEq A] (xs : List A) (cover : ∀ a, a ∈ xs)
    (op : A → A → A) (seed : Fin 5 → A) (out : A → Bool) {d k : Nat}
    (hd : 0 < d) (hdk : d ≤ k) (hsize : xs.length ≤ k) :
    CapturedAt k (fun w => out (apex op (radius d w) (initial seed w))) := by
  let enc : A → Fin xs.length := fun a => locate xs a (cover a)
  have inv (a : A) : xs.get (enc a) = a := get_locate xs a (cover a)
  let T : BinaryTable xs.length :=
    ⟨fun i j => enc (op (xs.get i) (xs.get j)), fun s => enc (seed s)⟩
  have hom (a b : A) : T.op (enc a) (enc b) = enc (op a b) := by
    change enc (op (xs.get (enc a)) (xs.get (enc b))) = _
    rw [inv, inv]
  have pos : 0 < xs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (enc (seed 0)).isLt
  let c : Probe := ⟨d, xs.length, T⟩
  have hc : c ∈ inventory k := mem_inventory.mpr ⟨⟨hd, hdk⟩, ⟨pos, hsize⟩⟩
  obtain ⟨pick, hp⟩ := signature_component hc
  let decode : Nat → Bool := fun j =>
    if hj : j < xs.length then out (xs.get ⟨j, hj⟩) else false
  have spec (i : Fin xs.length) : decode i.val = out (xs.get i) := by
    dsimp only [decode]
    split
    · rfl
    · rename_i hn
      exact False.elim (hn i.isLt)
  refine ⟨fun r => decode (pick r), ?_⟩
  intro w
  have transported : apex T.op (radius d w) (initial T.seed w) =
      enc (apex op (radius d w) (initial seed w)) :=
    apex_map op T.op enc hom (radius d w) (initial seed w)
  change decode (pick (signature k w)) = _
  rw [hp]
  change decode (apex T.op (radius d w) (initial T.seed w)).val = _
  rw [spec, transported, inv]

/-- A finite radius-one rule with an origin readout. -/
structure LocalRule (Q : Type) where
  states : List Q
  cover : ∀ q, q ∈ states
  update : Rule Q
  seed : Fin 5 → Q
  readBit : Q → Bool

def LocalRule.answer (L : LocalRule Q) (w : Word) (t : Nat) : Bool :=
  L.readBit (orbit (step L.update) t (initial L.seed w) 0)

def tiles (qs : List Q) : List (Tile Q) :=
  qs.map Tile.cell ++ qs.flatMap fun a => qs.map (Tile.pair a)

theorem tiles_complete {qs : List Q} (h : ∀ q, q ∈ qs) : ∀ u, u ∈ tiles qs := by
  intro u
  unfold tiles
  cases u with
  | cell a => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a, h a, rfl⟩))
  | pair a b =>
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨a, h a, List.mem_map.mpr ⟨b, h b, rfl⟩⟩))

theorem tiles_length (qs : List Q) :
    (tiles qs).length = qs.length + qs.length * qs.length := by
  have pairs (ps : List Q) :
      (ps.flatMap fun a => qs.map (Tile.pair a)).length = ps.length * qs.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  unfold tiles
  rw [List.length_append, List.length_map, pairs]

/-- `q + q*q` codes suffice for `q` listed states. -/
def LocalRule.level (L : LocalRule Q) (d : Nat) : Nat :=
  max d (L.states.length + L.states.length * L.states.length)

/-- Unconditional absorption for the local model at an arbitrary positive
clock exponent. No encoding, probe membership or decoder is assumed. -/
theorem local_absorption [DecidableEq Q] (L : LocalRule Q) (d : Nat) (hd : 0 < d) :
    CapturedAt (L.level d) (fun w => L.answer w (radius d w)) := by
  let seed : Fin 5 → Tile Q := fun s => .cell (L.seed s)
  let out : Tile Q → Bool := fun u =>
    match u with
    | .cell q => L.readBit q
    | .pair _ _ => false
  have hd' : d ≤ L.level d := Nat.le_max_left _ _
  have hs : (tiles L.states).length ≤ L.level d := by
    rw [tiles_length]
    exact Nat.le_max_right _ _
  obtain ⟨decode, h⟩ := capture_table (tiles L.states) (tiles_complete L.cover)
    (product L.update) seed out hd hd' hs
  refine ⟨decode, ?_⟩
  intro w
  rw [h]
  change out (apex (product L.update) (radius d w) (cells (initial L.seed w))) = _
  rw [apex_correct] <;> rfl

/-! ## Interface for a concrete machine compiler

To apply the result to a class of programs one still has to supply their
configuration semantics, the conversion to a finite one-tape representation
(including the persistent left marker), the local transition proof on valid
configurations, and a bound including return to and stabilization at the
origin. No such compiler, or complexity-class conclusion, is postulated.
-/

structure Machine (C : Type) where
  start : Word → C
  next : C → C
  readBit : C → Bool

variable {C : Type}

/-- One-step obligations only. No simulation over positive time is a field. -/
structure Presentation (M : Machine C) (L : LocalRule Q) where
  valid : C → Prop
  line : C → Int → Q
  start_valid : ∀ w, valid (M.start w)
  next_valid : ∀ c, valid c → valid (M.next c)
  start_line : ∀ w i, line (M.start w) i = L.seed (symbolAt w i)
  transition : ∀ c, valid c → ∀ i,
    line (M.next c) i = L.update (line c (i - 1)) (line c i) (line c (i + 1))
  read_origin : ∀ c, valid c → M.readBit c = L.readBit (line c 0)

theorem Presentation.simulates {M : Machine C} {L : LocalRule Q}
    (P : Presentation M L) (c : C) (hc : P.valid c) (t : Nat) :
    M.readBit (orbit M.next t c) = L.readBit (orbit (step L.update) t (P.line c) 0) := by
  induction t generalizing c with
  | zero => exact P.read_origin c hc
  | succ t ih =>
    have update : P.line (M.next c) = step L.update (P.line c) :=
      funext (P.transition c hc)
    change M.readBit (orbit M.next t (M.next c)) =
      L.readBit (orbit (step L.update) t (step L.update (P.line c)) 0)
    rw [ih (M.next c) (P.next_valid c hc), update]

theorem Presentation.answers {M : Machine C} {L : LocalRule Q}
    (P : Presentation M L) (w : Word) (t : Nat) :
    M.readBit (orbit M.next t (M.start w)) = L.answer w t := by
  have start : P.line (M.start w) = initial L.seed w := funext (P.start_line w)
  unfold LocalRule.answer
  rw [P.simulates _ (P.start_valid w), start]

theorem orbit_add (f : A → A) (r s : Nat) (x : A) :
    orbit f (r + s) x = orbit f s (orbit f r x) := by
  induction r generalizing x with
  | zero => rw [Nat.zero_add] <;> rfl
  | succ r ih =>
    rw [Nat.succ_add]
    exact ih (f x)

theorem orbit_stays (f : A → A) (x : A) (r s : Nat) (h : r ≤ s)
    (halt : f (orbit f r x) = orbit f r x) : orbit f s x = orbit f r x := by
  have fixed (u : Nat) : orbit f u (orbit f r x) = orbit f r x := by
    induction u with
    | zero => rfl
    | succ u ih => rw [orbit, halt, ih]
  calc
    orbit f s x = orbit f (r + (s - r)) x := by rw [Nat.add_sub_of_le h]
    _ = orbit f (s - r) (orbit f r x) := orbit_add f r (s - r) x
    _ = orbit f r x := fixed _

/-- The remaining clock and correctness certificate is about the *source*
run at its actual stopping time. It says nothing about triangular tables. -/
def HaltsWith (M : Machine C) (d : Nat) (test : Word → Bool) : Prop :=
  ∀ w, ∃ t, t ≤ radius d w ∧
    M.next (orbit M.next t (M.start w)) = orbit M.next t (M.start w) ∧
    M.readBit (orbit M.next t (M.start w)) = test w

/-- Conditional only on the source-level interface above. The same level
and decoder work for every input, even when stopping times vary. -/
theorem machine_absorption [DecidableEq Q] {M : Machine C} {L : LocalRule Q}
    (P : Presentation M L) {d : Nat} (hd : 0 < d) {test : Word → Bool}
    (halt : HaltsWith M d test) : CapturedAt (L.level d) test := by
  obtain ⟨decode, h⟩ := local_absorption L d hd
  refine ⟨decode, ?_⟩
  intro w
  obtain ⟨t, ht, fixed, correct⟩ := halt w
  calc
    decode (signature (L.level d) w) = L.answer w (radius d w) := h w
    _ = M.readBit (orbit M.next (radius d w) (M.start w)) := (P.answers w _).symm
    _ = M.readBit (orbit M.next t (M.start w)) :=
      congrArg M.readBit (orbit_stays M.next (M.start w) t (radius d w) ht fixed)
    _ = test w := correct

/-! ## Evaluation by stored rows

The functional `shrink` is an extensional specification. To avoid expanding
a binary tree of repeated calls, the following evaluator stores each new
row as a list. Its second result counts one binary operation for each entry
of each new row. This is not a bound on low-level machine instructions.
-/

private def materialize : (n : Nat) → Row A n → List A
  | 0, _ => []
  | n + 1, r => r ⟨0, Nat.zero_lt_succ n⟩ :: materialize n (fun i => r i.succ)

private theorem materialize_length (n : Nat) (r : Row A n) :
    (materialize n r).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [materialize, List.length_cons, ih]

private def scan (op : A → A → A) : A → List A → List A
  | _, [] => []
  | a, b :: bs => op a b :: scan op b bs

private def nextRow (op : A → A → A) : List A → List A
  | [] => []
  | a :: as => scan op a as

private theorem nextRow_materialize (op : A → A → A) (n : Nat) (r : Row A (n + 1)) :
    nextRow op (materialize (n + 1) r) = materialize n (merge op r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin (n + 1) := ⟨0, Nat.zero_lt_succ _⟩
    exact congrArg (List.cons (op (r j.castSucc) (r j.succ))) (ih (fun i => r i.succ))

private def roll (op : A → A → A) : Nat → List A → List A × Nat
  | 0, r => (r, 0)
  | t + 1, r =>
    let next := nextRow op r
    let count := next.length
    let rest := roll op t next
    (rest.1, count + rest.2)

private theorem roll_correct (op : A → A → A) (n s : Nat) (r : Row A (n + s)) :
    (roll op s (materialize (n + s) r)).1 = materialize n (shrink op n s r) ∧
    (roll op s (materialize (n + s) r)).2 ≤ s * (n + s) := by
  induction s with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ s ih =>
    obtain ⟨eq, bound⟩ := ih (merge op r)
    have row : nextRow op (materialize (n + (s + 1)) r) =
        materialize (n + s) (merge op r) := nextRow_materialize op (n + s) r
    simp only [roll, row, materialize_length]
    refine ⟨eq, ?_⟩
    rw [Nat.succ_mul, Nat.add_comm (s * _)]
    exact Nat.add_le_add (Nat.le_succ (n + s))
      (Nat.le_trans bound (Nat.mul_le_mul_left s (Nat.le_succ (n + s))))

def Probe.rolled (c : Probe) (w : Word) : List Nat × Nat :=
  let R := radius c.degree w
  let x := initial c.table.seed w
  let result := roll c.table.op (2 * R)
    (materialize (1 + 2 * R) (window (1 + 2 * R) x (-(R : Int))))
  (result.1.map Fin.val, result.2)

theorem Probe.rolled_correct (c : Probe) (w : Word) :
    (c.rolled w).1 = [c.answer w] ∧
    (c.rolled w).2 ≤ 2 * radius c.degree w * (1 + 2 * radius c.degree w) := by
  let R := radius c.degree w
  have h := roll_correct c.table.op 1 (2 * R)
    (window (1 + 2 * R) (initial c.table.seed w) (-(R : Int)))
  exact ⟨congrArg (List.map Fin.val) h.1, h.2⟩

def rollReport (w : Word) : List Probe → List Nat × Nat
  | [] => ([], 0)
  | c :: cs =>
    let head := c.rolled w
    let tail := rollReport w cs
    (head.1 ++ tail.1, head.2 + tail.2)

private theorem rollReport_correct (k : Nat) (w : Word) (cs : List Probe)
    (h : ∀ c ∈ cs, c.degree ≤ k) :
    (rollReport w cs).1 = report cs w ∧
    (rollReport w cs).2 ≤ cs.length * (2 * radius k w * (1 + 2 * radius k w)) := by
  induction cs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨he, hb⟩ := c.rolled_correct w
    obtain ⟨te, tb⟩ := ih (fun a ha => h a (List.mem_cons.mpr (.inr ha)))
    have hd := h c (List.mem_cons.mpr (.inl rfl))
    have hr : radius c.degree w ≤ radius k w :=
      Nat.pow_le_pow_right (show 0 < w.length + 2 by omega) hd
    have hs := Nat.mul_le_mul_left 2 hr
    have hc := Nat.le_trans hb (Nat.mul_le_mul hs (Nat.add_le_add (Nat.le_refl 1) hs))
    simp only [rollReport, List.length_cons]
    constructor
    · rw [he, te] <;> rfl
    · rw [Nat.succ_mul, Nat.add_comm (cs.length * _)]
      exact Nat.add_le_add hc tb

/-- At fixed level the factor `inventory.length` is independent of the word.
The displayed bound counts binary table entries evaluated, not the cost of
building an input encoding or implementing the evaluator on a TM. -/
theorem signature_rolling (k : Nat) (w : Word) :
    (rollReport w (inventory k)).1 = signature k w ∧
    (rollReport w (inventory k)).2 ≤
      (inventory k).length * (2 * radius k w * (1 + 2 * radius k w)) :=
  rollReport_correct k w (inventory k) (fun _ hc => (mem_inventory.mp hc).1.2)

end PNP.TriangleSimulation
