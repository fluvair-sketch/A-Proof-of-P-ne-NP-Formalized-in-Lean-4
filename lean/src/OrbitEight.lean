import RootGap

/-!
# Eight deterministic infinite sections

Three independent input bits are sufficient for exact uniform star
marginals away from the root. At the root the construction occupies the
eight extendible events only. The consecutive links follow a permutation
of the odd four-bit matrices with period dividing four.
-/
namespace OrbitEight
open DoubleRail MagicGrid

abbrev Seed := Bool × Bool × Bool

def vector (s : Seed) : Triple := fun i =>
  if i=0 then s.1 else if i=1 then s.2.2 else s.1 ^^ s.2.2

def grid (s : Seed) : Grid := fun i j => vector s (i+j)

def first (s : Seed) : Block := fun a b =>
  if a then false else (s.1 ^^ s.2.1) ^^ b

def block (s : Seed) : Block := fun a b =>
  if a then (if b then !((s.1 ^^ s.2.1) ^^ s.2.2) else s.2.2)
  else if b then s.2.1 else s.1

def turn (A : Block) : Block := fun a b => A b (!a) ^^ b

def odd (A : Block) := (A false false ^^ A false true) ^^ (A true false ^^ A true true)

def drive (s : Seed) : ℕ → Block
  | 0 => block s
  | i+1 => turn (drive s i)

def orbit (s : Seed) : Board where
  core := grid s
  link
    | 0 => first s
    | i+1 => drive s i

theorem cycle (A : Block) : turn (turn (turn (turn A))) = A := by
  funext a b
  cases a <;> cases b <;> simp [turn]

theorem born (s : Seed) : odd (block s) = true := by
  rcases s with ⟨a,b,c⟩; revert a b c; decide

theorem next (s : Seed) (i : ℕ) : drive s (i+1) = turn (drive s i) := rfl

theorem repeats (s : Seed) (i : ℕ) : drive s (i+4) = drive s i := cycle (drive s i)

private theorem rows (A : Block) (h : odd A = true) (z : Bool) :
    (A false z ^^ A true z) = (turn A z false ^^ turn A z true) := by
  have f : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = true →
      (a ^^ c) = (b ^^ (!d)) ∧ (b ^^ d) = (a ^^ (!c)) := by decide
  obtain ⟨l,r⟩ := f (A false false) (A false true) (A true false) (A true true) h
  cases z
  · simpa [turn] using l
  · simpa [turn] using r

theorem odd_all (s : Seed) (i : ℕ) : odd (drive s i) = true := by
  have keep (A : Block) : odd (turn A) = odd A := by
    have eq : ∀ a b c d : Bool, ((b ^^ (!d)) ^^ (a ^^ (!c))) = ((a ^^ b) ^^ (c ^^ d)) := by decide
    simpa [turn,odd] using eq (A false false) (A false true) (A true false) (A true true)
  induction i with
  | zero => exact born _
  | succ i ih => rw [next,keep,ih]

theorem global (s : Seed) (v : Vertex) : okAt (orbit s) v := by
  cases v with
  | base q =>
    obtain ⟨x,i⟩ := q
    obtain ⟨a,b,c⟩ := s
    exact (by decide : ∀ a b c x : Bool, ∀ i : Idx,
      parityOf (DoubleRail.read (orbit (a,b,c)) (.base (x,i))) = want (.base (x,i))) a b c x i
  | level i z =>
    cases i with
    | zero =>
      obtain ⟨a,b,c⟩ := s
      exact (by decide : ∀ a b c z : Bool,
        parityOf (DoubleRail.read (orbit (a,b,c)) (.level 0 z)) = false) a b c z
    | succ i =>
      have e := rows _ (odd_all s i) z
      change (false ^^ ((drive s i false z ^^ drive s i true z) ^^
        (drive s (i+1) z false ^^ drive s (i+1) z true))) = false
      rw [next,e];simp

theorem lawful (s : Seed) : RootGap.ports (orbit s) ∧ ∀ v, okAt (orbit s) v :=
  ⟨fun _ => rfl,global s⟩

/-- The eight seed values are all distinguished at the root, and they
realize every extendible outcome, by recovering the three bits. -/
def invert (t : Triple) (l : Bool) : Seed := (t 1,t 1 ^^ l,t 2)

theorem recovers (s : Seed) :
    invert (see (orbit s).core hub) ((orbit s).link 0 false false) = s := by
  rcases s with ⟨a,b,c⟩;revert a b c;decide

theorem full_root {t : Triple} {l r : Bool} (possible : RootGap.extendsStar t l r) :
    DoubleRail.read (orbit (invert t l)) (.base hub) = RootGap.record t l r := by
  obtain ⟨ok,ne⟩ := (RootGap.classify _ _ _).mp possible
  have rt : r = !l := (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ ne
  have eq : (t 1 ^^ t 2) = t 0 :=
    (by decide : ∀ a b c d e : Bool, (((a ^^ b) ^^ c) ^^ (d ^^ e)) = true → d ≠ e →
      (b ^^ c) = a) _ _ _ _ _ ok ne
  have grid_read : see (orbit (invert t l)).core hub = t := by
    funext i
    have cases3 := (by decide : ∀ i : Idx, i=0 ∨ i=1 ∨ i=2) i
    rcases cases3 with e|e|e <;> subst i
    · exact eq
    · rfl
    · rfl
  rw [DoubleRail.read,grid_read,rt]
  have fst : (orbit (invert t l)).link 0 false false = l := by simp [orbit,invert,first]
  have snd : (orbit (invert t l)).link 0 false true = !l := by simp [orbit,invert,first]
  rw [ite_eq_left rfl,ite_eq_left rfl,fst,snd];rfl
end OrbitEight
