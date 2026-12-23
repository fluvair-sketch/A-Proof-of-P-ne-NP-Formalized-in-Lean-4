import PairedQueries

/-! Visibility of the opening is distinct from finding its position.
In the old paired oracle, flipping the side of an address gives a seam
fault precisely over its hidden n-bit word. Both endpoint tests can
be implemented using Boolean vertices of the graph extension. -/
namespace FiberOracle
open BarrierRoundTrip
open ProjectedDensity (Witness)
open ExtensionBound (Tree vertex)
open MvPolynomial
open scoped Classical
noncomputable section

variable {n : ℕ}
def hole (b : Bool) (z : Witness n) (c : Bool) (a : Witness n) :=
  decide (Paired.emptyAt b z (c,a))
def gap (b : Bool) (z : Witness n) (c : Bool) (a : Witness n) :=
  hole b z c a ≠ hole b z (!c) a

theorem pair (b : Bool) (z : Witness n) (c : Bool) (a : Witness n) :
    gap b z c a ↔ a=z := by
  unfold gap hole
  by_cases eq : a=z <;> cases c <;> cases b <;> simp [Paired.isolated,eq]

def other (a : Witness n) : Witness n := fun j => !(a j)
theorem away (hn : 0 < n) (a : Witness n) : other a ≠ a := by
  intro e
  have h := congrFun e ⟨0,hn⟩
  unfold other at h
  exact (by decide : ∀ b : Bool, (!b) ≠ b) _ h

/-- Either endpoint can be tested without learning the hidden orientation. -/
theorem probe (hn : 0 < n) (b : Bool) (z a : Witness n) :
    Paired.edge b z (false,other a) (false,other a,a) ↔ a=z := by
  constructor
  · exact fun h => h.2.2.1
  · intro e;subst z
    exact ⟨rfl,rfl,rfl,Or.inl (away hn _)⟩

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)]

/-- The local rule retains just the endpoint in side false. -/
def pin (b : Bool) (z : Witness n) (l : Paired.Left n) :=
  l.1=false ∧ Paired.edge b z (false,other l.2) (false,other l.2,l.2)

theorem singleton (hn : 0 < n) (b : Bool) (z : Witness n) (l : Paired.Left n) :
    pin b z l ↔ l = (false,z) := by
  rw [pin,probe hn]
  rw [Prod.ext_iff]

inductive Search (K : ι → Type) (n : ℕ) where
  | out (xs : List (Witness n))
  | ask (i : ι) (p : Paired.Axis n → K i) (next : K i → Search K n)

abbrev Input (K : ι → Type) (n : ℕ) [∀ i, Field (K i)] :=
  ∀ i, MvPolynomial (Paired.Axis n) (K i)

def run (P : Input K n) : Search K n → List (Witness n)
  | .out xs => xs
  | .ask i p f => run P (f (eval p (P i)))

def spent (P : Input K n) : Search K n → ℕ
  | .out _ => 0
  | .ask i p f => spent P (f (eval p (P i))) + 1

def covers (R : Search K n) := ∀ b z (P : Input K n),
    (∀ i, Paired.valid b z (P i)) → z ∈ run P R

/-- Convert a candidate list back into the one-bit problem, by testing
one diagonal Boolean vertex per candidate, in the true component. -/
def finish (i : ι) : List (Witness n) → Tree K (Paired.Axis n)
  | [] => .leaf true
  | a::as => .ask i (vertex (Paired.point (true,a) (true,a,a)))
    (fun v => if v=1 then .leaf false else finish i as)

def decideBit (i : ι) : Search K n → Tree K (Paired.Axis n)
  | .out xs => finish i xs
  | .ask j p f => .ask j p fun v => decideBit i (f v)

theorem finish_cost (i : ι) (P : Input K n) (xs : List (Witness n)) :
    Stack.spent (finish i xs) P ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [finish,Stack.spent,List.length_cons]
    apply Nat.succ_le_succ
    split
    · exact Nat.zero_le _
    · exact ih

theorem finish_value (i : ι) (P : Input K n) (xs : List (Witness n))
    (b : Bool) (z : Witness n) (ok : Paired.valid b z (P i)) :
    (finish i xs).run P = true ↔ (z ∈ xs → b=true) := by
  induction xs with
  | nil => simp [finish,Tree.run]
  | cons a xs ih =>
    rw [finish,Tree.run,ok.2]
    by_cases e : a=z
    · subst a;cases b <;> simp [Paired.diagonal,Tree.run,ih] at *
    · simp [Paired.diagonal,e,Ne.symm e,ih]

theorem price (i : ι) (P : Input K n) (R : Search K n) :
    Stack.spent (decideBit i R) P ≤ spent P R + (run P R).length := by
  induction R with
  | out xs => simpa only [decideBit,spent,run,Nat.zero_add] using finish_cost i P xs
  | ask j p f ih =>
    rw [decideBit,Stack.spent,spent,run,Nat.add_right_comm]
    exact Nat.succ_le_succ (ih _)

theorem value (i : ι) (P : Input K n) (R : Search K n) :
    (decideBit i R).run P = (finish i (run P R)).run P := by
  induction R with
  | out xs => rfl
  | ask j p f ih => rw [decideBit,Tree.run,run,ih]

theorem lower [∀ i, Fintype (K i)] (i : ι) (R : Search K n) (wins : covers R) :
    ∃ (b : Bool) (z : Witness n) (P : Input K n), (∀ j, Paired.valid b z (P j)) ∧
      2^n ≤ spent P R + (run P R).length := by
  have solves : Paired.solves (decideBit i R) := by
    intro b z P valid
    rw [value,finish_value i P _ b z (valid i)]
    exact ⟨fun h => h (wins _ _ _ valid),fun h _ => h⟩
  obtain ⟨b,z,P,valid,hard⟩ := Paired.actual _ solves
  exact ⟨b,z,P,valid,hard.trans (price i P R)⟩

end
end FiberOracle
#print axioms FiberOracle.pair
#print axioms FiberOracle.probe
#print axioms FiberOracle.singleton
#print axioms FiberOracle.lower
