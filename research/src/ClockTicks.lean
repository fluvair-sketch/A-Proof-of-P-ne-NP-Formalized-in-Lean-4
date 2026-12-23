import ClockUniform

/-! Check the dependence on the clock encoding. The 13b mask reads
one physical coordinate of *every* half-weave. Account for arbitrary
tick directions, including nonuniform ones. No clock encoding is an
axiom of P or NP. -/
namespace BarrierRoundTrip.Preset
open Weave.OddCube (Corner Filling bitXor add origin)
open Weave.Cauchy (encode encodeAt half pick)
open Weave.SharedFaces (all8)
open Weave.KernelConstants (kappa)
open Stars (W)
open Thread (Built)
open scoped Classical
noncomputable section

private theorem tap_add (x y : BitVec 12) :
    K15Code.read13b (x ^^^ y) = (K15Code.read13b x ^^ K15Code.read13b y) := by
  unfold K15Code.read13b
  simp only [BitVec.getLsbD_xor]
  have zip : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  rw [zip (x.getLsbD 5) (y.getLsbD 5),zip (x.getLsbD 4) (y.getLsbD 4),
      zip (x.getLsbD 3) (y.getLsbD 3),zip (x.getLsbD 1) (y.getLsbD 1),
      zip (x.getLsbD 0) (y.getLsbD 0)]

private theorem column (i : Corner) (b : Bool) :
    K15Code.read13b (pick b (kappa i)) = (decide (i=origin) && b) := by
  rcases i with ⟨p,q,r⟩
  cases p <;> cases q <;> cases r <;> cases b <;> decide

private def select (f : Filling) : List Corner → Bool
  | [] => false
  | i::is => (decide (i=origin) && f i) ^^ select f is

private theorem reads (f : Filling) (l : List Corner) :
    K15Code.read13b (encodeAt l f) = select f l := by
  induction l with
  | nil => rw [encodeAt,select];decide
  | cons i rest ih =>
    rw [encodeAt,tap_add,column,ih,select]

theorem physical (f : Filling) (i : Corner) : K15Code.read13b (half f i)=f i := by
  unfold half encode
  rw [reads]
  have e : add origin i=i := by
    rcases i with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> rfl
  simp [all8,select,origin] at *
  exact congrArg f e

/-- Every nonconstant additive one-bit counter is parity. -/
theorem unique_bit (b : ℕ → Bool) (hom : ∀ m n, b (m+n)=(b m ^^ b n))
    (moves : ∃ n, b n=true) : b=oddBit := by
  have zero : b 0=false := by simpa using hom 0 0
  have one : b 1=true := by
    by_contra no
    have off : b 1=false := by simpa using no
    have all (n : ℕ) : b n=false := by
      induction n with
      | zero => exact zero
      | succ n ih => rw [hom,ih,off,Bool.false_xor]
    obtain ⟨n,e⟩ := moves
    rw [all] at e;contradiction
  funext n
  induction n with
  | zero => exact zero
  | succ n ih => rw [hom,odd_add,ih,one];rfl

def advances (F : ℕ → Filling) (d : Filling) :=
  ∀ n i, F (n+1) i=(F n i ^^ d i)

theorem affine_step {F : ℕ → Filling} {d : Filling} (step : advances F d) (n : ℕ) (i : Corner) :
    F n i = (F 0 i ^^ (oddBit n && d i)) := by
  induction n with
  | zero => change _ = (F 0 i ^^ false);exact (Bool.xor_false _).symm
  | succ n ih =>
    rw [step,ih,odd_add,show oddBit 1=true by decide]
    exact (by decide : ∀ p q r : Bool,
      ((p ^^ (q && r)) ^^ r)=(p ^^ ((q ^^ true) && r))) _ _ _

theorem direction {F : ℕ → Filling} {d : Filling} (step : advances F d)
    (w : Window) (i : Corner) :
    (F w.remaining i ^^ F w.elapsed i) = (w.shift && d i) := by
  rw [affine_step step w.remaining,affine_step step w.elapsed,← w.phase]
  exact (by decide : ∀ f a b z : Bool,
    ((f ^^ (a && z)) ^^ (f ^^ (b && z))) = ((a ^^ b) && z)) _ _ _ _

/-- Even when only some corner counters advance, the time difference
is the actual old residue applied to that subset of coordinates. -/
theorem arbitrary {x y : W} (ok : Built x y) {F : ℕ → Filling} {d : Filling}
    (step : advances F d) (w : Window) (a : W) (i : Corner) :
    (K15Code.read13b (half (Plain.residue y a (F w.remaining)) i) ^^
     K15Code.read13b (half (Plain.residue y a (F w.elapsed)) i)) =
    (w.shift && Plain.residue y a d i) := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  rw [physical,physical,Plain.spike ok u,Plain.spike ok u,Plain.spike ok u]
  split
  · exact direction step _ _
  · exact (Bool.and_false _).symm

/-- A nontrivial tick independent of the choice of corner has only
one possible direction. Dropping the symmetry assumption admits
other directions, covered by arbitrary above. -/
theorem canonical {F : ℕ → Filling} {d : Filling} (step : advances F d)
    (initial : F 0=K15Code.f) (symm : ∀ i j, d (add i j)=d j) (nonzero : ∃ i, d i=true) :
    d=(fun _ => true) ∧ F=ticks := by
  obtain ⟨i,hit⟩ := nonzero
  have all (j : Corner) : d j=true := by
    have z := symm (add j i) i
    have e : add (add j i) i = j := by
      rw [Weave.OddCube.add_comm,Weave.OddCube.add_comm j i,Weave.OddCube.add_left_cancel]
    rw [e,hit] at z;exact z
  refine ⟨funext all,?_⟩
  funext n j
  rw [affine_step step,initial,all,Bool.and_true,ticks,mask]
  cases K15Code.f j <;> cases oddBit n <;> rfl

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.physical
#print axioms BarrierRoundTrip.Preset.unique_bit
#print axioms BarrierRoundTrip.Preset.arbitrary
#print axioms BarrierRoundTrip.Preset.canonical
