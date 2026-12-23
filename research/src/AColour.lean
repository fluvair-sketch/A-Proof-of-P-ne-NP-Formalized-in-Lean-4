import AChoose

/-! The group-theoretic compiler is an external mathematical theorem,
not an axiom of the project. We isolate its numerical and polynomial-
time contract as an explicit parameter. The counter and all arithmetic
identities are proved independently of that parameter. -/
namespace KnotRoundTrip.Next.Ambiguity
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (marks Public Built allowed)
open Plain (sound price)
open Stars (W)
open Register (Gate origin)
open Guard (word start)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {x y : W}

/-- The number supplied to the parsimonious reduction is #tokens. -/
def total (d : Gate) (x : W) := 15+120*(tokens d x).card
def gate (d : Gate) : Gate := Sign.lift (trim d)

theorem gate_fast (p : Public d) : Public (gate d) :=
  Sign.public_cut (fast p)
theorem gate_safe (b : Built x y) (s : sound x y (d x)) : sound x y (gate d x) :=
  Sign.safe b (safe b s)

theorem at_guard (d : Gate) (z : W) :
    marks (word z) (gate d (word z))=pool (trim d) z := by
  let x := word z
  have k : Thread.candidate x (start x) := (Guard.preset z).1
  have u : origin x<start x :=
    Thread.preferred (Shores.repeated_side _ _) (show Shores.side (start x)=true from rfl)
      (by rw [origin,Shores.repeated,List.length_replicate,Shores.span];omega)
  have a := (Thread.leading_iff _ _ ((Thread.fallback x).1.trans k.1.symm)).mpr u
  have off : trim d x (origin x)=false := by
    rw [trim,decide_eq_true ⟨k,a⟩];simp
  change marks x (Sign.cut x (trim d x))=TwistWord.positive x (trim d)
  ext v
  simp only [marks,Finset.mem_filter,Sign.cut,Bool.and_eq_true_iff,decide_eq_true_iff,
    TwistWord.positive]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,t⟩
    exact ⟨fun e => Bool.false_ne_true (off.symm.trans (e ▸ h)),t,h⟩
  exact fun h => ⟨h.2.2,h.2.1⟩

theorem cash (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x)) (z : W) :
    let x := word z
    price x (g x) (gate d x)=1+2*excess d z ∧
    price x (g x) (gate d x)≤price x (g x) (d x) ∧
    total (gate d) x=15*(1+2*excess d z)^2 := by
  let x := word z
  have t := gate_safe (b x) (s x)
  have v := Cube.marked_count (b x) t
  have h := (as_pair b (fun y => safe (b y) (s y)) z).1
  have j := (exact b s z).1
  rw [at_guard d z,h,← j] at v
  have m := (exact b s z).2.1
  have l : 1 + 2 * (TwistWord.surplus x (g x) d).card ≤ price x (g x) (d x) :=
    (TwistWord.exact (b x) (s x) ((ThreeSAT.mem_language_iff_witness _).mpr
      ⟨[],Guard.empty z⟩) Weave.OddCube.origin).2.2.1
  have e : price x (g x) (gate d x)=1+2*excess d z := by omega
  exact ⟨e,e.le.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left 2 m) 1).trans l),
    (paid (b x) t).1.trans (by rw [e])⟩

theorem equivalences (b : ∀ x, Built x (g x)) (s : ∀ x, sound x (g x) (d x))
    (z : W) (i : Corner) :
    let x := word z
    (total (gate d) x=15 ↔ z∈zero g d i) ∧
    (total (gate d) x=15 ↔ price x (g x) (gate d x)=1) ∧
    (total (gate d) x=15 ↔ Brunnian.groupWord (TwistWord.whole x (g x) (trim d) i)=1) ∧
    Jones.Laurent.Coefficient (TwistWord.gain x (g x) (trim d) i)
      (-12*((price x (g x) (gate d x):ℤ)-1)^2) := by
  let x := word z
  obtain ⟨v,_,_⟩ := cash b s z
  have a : total (gate d) x=15 ↔ price x (g x) (gate d x)=1 := by
    rw [← (paid (b x) (gate_safe (b x) (s x))).2,total]
    omega
  have q : total (gate d) x=15 ↔ z∈zero g d i := by
    rw [a,v,complement b s i,Set.mem_compl_iff,condition];omega
  have cert := TwistWord.coefficient (b x) (trim d) i
  have m : TwistWord.index x (trim d)= -(excess d z:ℤ) := by
    have j := (exact b s z).2.2.1
    dsimp only [x];omega
  rw [m] at cert
  refine ⟨q,a,q.trans (TwistWord.measures (b x) (trim d) i).1,?_⟩
  rw [v]
  push_cast
  convert cert using 1
  ring

/-- Mathematical interface for the A5 double-transposition specialization
of the *external* Kuperberg--Samperton theorem. No existence of this
compiler is asserted by the Lean proof itself. -/
def KS (H Fox : W → ℕ) (isKnot : W → Prop) : Prop :=
  ∀ S : W → Finset W, Counter S →
    ∃ f, f∈FP ∧ ∀ x, isKnot (f x) ∧ H (f x)=15+120*(S x).card ∧ Fox (f x)=3

theorem realize {H Fox : W → ℕ} {isKnot : W → Prop} (ks : KS H Fox isKnot)
    (b : ∀ x, Built x (g x)) (p : Public d) (s : ∀ x, sound x (g x) (d x)) :
    ∃ f, f∈FP ∧ ∀ x, isKnot (f x) ∧ H (f x)=15*(price x (g x) (d x))^2 ∧ Fox (f x)=3 := by
  obtain ⟨f,t,h⟩ := ks _ (computed p)
  exact ⟨f,t,fun x => ⟨(h x).1,(h x).2.1.trans (paid (b x) (s x)).1,(h x).2.2⟩⟩

end
end KnotRoundTrip.Next.Ambiguity
