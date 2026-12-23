import VKernel

/-! Explicit quantifiers for the combined game. The reader can take
length-dependent decisions, and may even process the entire answer
sequence. The raw query prefix is outside this particular observation
unless its bits have been supplied by the stated level. -/
namespace KnotRoundTrip.Next.Batch
open Complexity BarrierRoundTrip LivePairs LiveFork EqualReturn FixedTests
open SixPorts (Role)
open SignedSweep Clockless Book
open Ports (Bits)
open scoped Classical
noncomputable section

abbrev Form := Bits × List ℕ × List Move
abbrev Views := List ℕ × (Bool → List ℕ)
abbrev Record := ℕ × (Role → Form × Views)
def record (g : Bits → Bits) (k : ℕ) (z : Bits) : Record :=
  (z.length, fun a => (FlatEndpoint.publicShape (role g z a),exposed k (role g z a)))

structure Plan where
  steer : Record → Switch.Policy
  decide : Record → (ℕ → Switch.Receipt) → Bool

def sequence (s : Plan) (v : Record) := Switch.play (s.steer v)
def result (s : Plan) (v : Record) := s.decide v (Switch.log (sequence s v))
def wins (g : Bits → Bits) (k : ℕ) (s : Plan) := ∀ z b,
  Forced (query g z) b → result s (record g k z)=b

variable {g : Bits → Bits} {k : ℕ} {z t : Bits}
theorem identical (o : Opposite g k z t) : record g k z=record g k t := by
  refine Prod.ext o.equal (funext fun a => Prod.ext ?_ (o.visible a))
  have h := o.six a a
  have src := (lengths h).1
  exact Prod.ext src (Prod.ext (length_blind h id) (congrArg script (same_schedule src)))

theorem stable (o : Opposite g k z t) (s : Plan) :
    let v := record g k z
    record g k t=v ∧ ¬wins g k s ∧
    (∃ w, ∀ n, Switch.Both (query g z) false w (sequence s v) n) ∧
    (∃ w, ∀ n, Switch.Both (query g t) true w (sequence s v) n) := by
  have e := identical o
  refine ⟨e.symm,?_,Switch.direction o.left _,Switch.direction o.right _⟩
  intro h
  exact Bool.false_ne_true ((h _ _ o.left).symm.trans
    ((congrArg (result s) e).trans (h _ _ o.right)))

/-- The same finite signature suffices under collapse. This direction
uses membership of the extension language in NP. -/
theorem under (eq : P=NP) (g : Bits → Bits) : ∃ k s, wins g k s := by
  have h : PNP.PrefixLanguage.language ∈ P := by
    rw [eq];exact PNP.PrefixLanguage.mem_NP
  obtain ⟨k,d,f⟩ := (test_iff _).mp h
  let s : Plan := ⟨fun _ _ _ => ⟨false,false,false⟩,fun v _ => d ((v.2 none).2.2 true)⟩
  refine ⟨k,s,fun z b h => Bool.eq_iff_iff.mpr ?_⟩
  let q := child (query g z) true
  change d (PNP.TriangleSimulation.signature k (packed q))=true ↔ b=true
  rw [f,decide_eq_true_iff,packed,PNP.PrefixLanguage.language,mem_pairLang_pair]
  exact (h.2 true).trans eq_comm

theorem game (p : Prints task g) :
    P=NP ↔ ∃ k s, wins g k s := by
  refine ⟨fun eq => under eq g,?_⟩
  rintro ⟨m,s,u⟩
  by_contra ne
  have source := Positive.Lap.r1_strength.mpr ne
  obtain ⟨_,_,o⟩ := (target p).mp source m
  exact (stable o s).2.1 u

/-- An even simpler equivalent formulation: a length-dependent
decoder for one fixed finite public signature alphabet. -/
def withAdvice (g : Bits → Bits) :=
  ∃ k, ∃ d : ℕ → List ℕ → Bool, ∀ z b, Forced (query g z) b →
    d z.length (view k (query g z))=b

theorem finite_advice (p : Prints task g) : withAdvice g ↔ P=NP := by
  constructor
  · rintro ⟨k,d,h⟩
    apply (game p).mpr
    exact ⟨k,⟨fun _ _ _ => ⟨false,false,false⟩,fun v _ => d v.1 (v.2 none).2.1⟩,h⟩
  intro eq
  have u : {w | w∈PNP.PrefixLanguage.language}∈P := by
    rw [eq];exact PNP.PrefixLanguage.mem_NP
  obtain ⟨k,d,h⟩ := (test_iff _).mp u
  obtain ⟨j,children⟩ := SameCenter.next_bit k
  let labels := fun v => ∃ z, view j (query g z)=v ∧ Forced (query g z) true
  refine ⟨j,fun _ v => decide (labels v),fun z b f => Bool.eq_iff_iff.mpr ?_⟩
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨w,e,t⟩
    have cap : PNP.TriangleSimulation.CapturedAt k
        (fun x => decide (x∈{w | w∈PNP.PrefixLanguage.language})) := ⟨d,h⟩
    have both := cap.constant_on_types (u:=packed (child (query g w) true))
      (v:=packed (child (query g z) true)) (children _ _ e true)
    have same : yes (child (query g w) true) ↔ yes (child (query g z) true) := by
      have e' := decide_eq_decide.mp both
      simp only [Set.mem_ofPred_eq,packed,PNP.PrefixLanguage.language,mem_pairLang_pair] at e'
      exact e'
    exact ((f.2 true).mp (same.mp ((t.2 true).mpr rfl))).symm
  intro b'
  subst b;exact ⟨z,rfl,f⟩
end
end KnotRoundTrip.Next.Batch
