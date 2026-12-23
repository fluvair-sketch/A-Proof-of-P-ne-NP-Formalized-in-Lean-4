import CSix

/-! Bit-parallel calculation checked against the mathematical apex.
The low bit is the left site. Bits past the current interval are
never used in the proof. In particular there is no change of boundary. -/
namespace KnotRoundTrip.Next.Six
open PNP.TriangleSimulation

abbrev Four (A : Type) := A × A × A × A

def ink (q : Q) : Four Bool :=
  (decide (base q=0),decide (base q=1),decide (base q=2),fibre q)

theorem unique : Function.Injective ink := by
  unfold Function.Injective
  decide +kernel

def pixel (p : Four ℕ) (i : ℕ) : Four Bool :=
  (p.1.testBit i,p.2.1.testBit i,p.2.2.1.testBit i,p.2.2.2.testBit i)

def gate (a b : Four Bool) : Four Bool :=
  ((a.1 && b.1) || (a.2.1 && b.2.2.1) || (a.2.2.1 && b.2.1),
   (a.1 && b.2.2.1) || (a.2.1 && b.2.1) || (a.2.2.1 && b.1),
   (a.1 && b.2.1) || (a.2.1 && b.1) || (a.2.2.1 && b.2.2.1),
   b.2.2.2 ^^ (((a.2.1 ^^ b.2.1) || (a.2.2.1 ^^ b.2.2.1)) && a.2.2.2))

theorem valid : ∀ a b, gate (ink a) (ink b)=ink (op a b) := by
  decide +kernel

def advance (p : Four ℕ) : Four ℕ :=
  let (x,y,z,t) := p
  ((x &&& (x/2)) ||| (y &&& (z/2)) ||| (z &&& (y/2)),
   (x &&& (z/2)) ||| (y &&& (y/2)) ||| (z &&& (x/2)),
   (x &&& (y/2)) ||| (y &&& (x/2)) ||| (z &&& (z/2)),
   (t/2) ^^^ (((y ^^^ (y/2)) ||| (z ^^^ (z/2))) &&& t))

theorem point (p : Four ℕ) (i : ℕ) :
    pixel (advance p) i=gate (pixel p i) (pixel p (i+1)) := by
  rcases p with ⟨x,y,z,t⟩
  simp only [pixel,advance,gate,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,Nat.testBit_div_two]

def bits (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,k => 2*bits f n (k+1)+(f k).toNat

theorem bit (f : ℕ → Bool) (n k i : ℕ) (low : i<n) :
    (bits f n k).testBit i=f (k+i) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    rw [bits]
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.add_zero]
      cases f k <;> simp
    | succ i =>
      rw [Nat.testBit_add_one,show (2*bits f n (k+1)+(f k).toNat)/2=bits f n (k+1) by
        have e : (f k).toNat ≤ 1 := by cases f k <;> decide
        omega, ih _ _ (by omega)]
      congr 1; omega

def start (f : ℕ → Q) (n : ℕ) : Four ℕ :=
  (bits (fun j => (ink (f j)).1) n 0,bits (fun j => (ink (f j)).2.1) n 0,
    bits (fun j => (ink (f j)).2.2.1) n 0,bits (fun j => (ink (f j)).2.2.2) n 0)

theorem read_start (f : ℕ → Q) (n i : ℕ) (low : i<n) :
    pixel (start f n) i=ink (f i) := by
  simp only [pixel,start,bit _ _ _ _ low,Nat.zero_add]

def steps : ℕ → Four ℕ → Four ℕ
  | 0,p => p
  | n+1,p => steps n (advance p)

theorem read_steps (n : ℕ) (w : Row Q (1+n)) (p : Four ℕ)
    (init : ∀ j : Fin (1+n), pixel p j.val=ink (w j)) :
    pixel (steps n p) 0=ink (shrink op 1 n w 0) := by
  induction n generalizing p with
  | zero => exact init 0
  | succ n ih =>
    rw [shrink,steps]
    apply ih
    intro i
    rw [point,show pixel p i.val=ink (w i.castSucc) from init i.castSucc,show pixel p (i.val+1)=ink (w i.succ) from init i.succ,valid]
    rfl

def calcBits (s : Fin 5 → Q) (w : Word) :=
  let r := w.length+2
  let f := fun j : ℕ => initial s w (-(r:ℤ)+j)
  pixel (steps (2*r) (start f (1+2*r))) 0

def sensor (s : Fin 5 → Q) : Probe := ⟨1,6,⟨op,s⟩⟩
theorem certify (s : Fin 5 → Q) (w : Word) (v : Q)
    (c : calcBits s w=ink v) : (sensor s).answer w=v.val := by
  let r := w.length+2
  let f := fun j : ℕ => initial s w (-(r:ℤ)+j)
  have e := read_steps (2*r) (window _ (initial s w) (-(r:ℤ)))
    (start f (1+2*r)) (fun j => read_start f _ _ j.isLt)
  change calcBits s w=ink (apex op r (initial s w)) at e
  have h : radius 1 w=r := pow_one _
  change (apex op (radius 1 w) (initial s w)).val=v.val
  rw [h,unique (e.symm.trans c)]

end KnotRoundTrip.Next.Six
