import PairedCodec

/-! A joint oracle counterexample for the genuine one-bit question.
Every external input has a unique hole, independently of the answer.
Even the full combined low-degree extension is exposed, not merely
separate evaluations at the two Boolean sides. -/
namespace BarrierRoundTrip.Paired
open Complexity Joint MvPolynomial
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, Field (K i)]

def extras (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, Field (K i)]
    (tag : ι ↪ W) : Port K
  | [] => .constant false
  | false::w => Matching.parse K tag w
  | true::w => parse K tag w

def full (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :=
  Joint.read (Joint.rich i U (Guarded.codec K tag) (extras K tag)) A

theorem access (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :
    (∀ z, full i U tag A (true::z) = Guarded.base i (panels A) (true::z)) ∧
    (∀ z, full i U tag A (false::false::z) = U z) ∧
    (∀ p : Guarded.Packet K, full i U tag A (false::true::false::p.word tag) =
      Guarded.binary (K p.i) (eval p.x (Guarded.ext (panels A) p.n p.i)) p.j) ∧
    (∀ p : Matching.Packet K, full i U tag A (false::true::true::false::p.word tag) =
      Guarded.binary (K p.i) (eval p.x (Matching.ext A p.n p.i)) p.j) ∧
    (∀ p : Packet K, full i U tag A (false::true::true::true::p.word tag) =
      Guarded.binary (K p.i) (eval p.x (ext A p.n p.i)) p.j) := by
  obtain ⟨r,u,a,b⟩ := wiring i U (Guarded.codec K tag) (extras K tag) A
  exact ⟨r,u,fun p => a _ p.asRequest (Guarded.encode_packet tag p),
    fun p => (b (false::p.word tag)).trans (Matching.decode tag A p),
    fun p => (b (true::p.word tag)).trans (decode tag A p)⟩

omit [∀ i, Fintype (K i)] in
def target (A : Data K) : Language :=
  {x | ∃ a, emptyAt (A x.length).bit (A x.length).key (true,a)}

omit [∀ i, Fintype (K i)] in
theorem same_target (A : Data K) : target A = goal A :=
  Set.ext fun _ => first_bit _ _

def Outside (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :=
  let L := target A
  let B := Guarded.base i (panels A)
  let O := full i U tag A
  AccessGap.represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧
  (∀ n, ∃! l, emptyAt (A n).bit (A n).key l) ∧
  (∀ n, ∃ l r, edge (A n).bit (A n).key l r) ∧
  (∀ n j t, degreeOf t (ext A n j) ≤ 2) ∧
  (∀ b N, ∃ n ≥ N, (A n).bit=b) ∧
  L ∉ PH ∧ ¬Shores.Expresses L ∧ ¬Relative.fast O L ∧
  (∀ H ∈ PH, ¬Relative.fast (ExtraOracle.plus O H) L)

theorem coexist (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    ∃ A : Data K, Outside i U tag A := by
  obtain ⟨A,rep,cert,no,absent,fail,all⟩ :=
    Joint.common i U (Guarded.codec K tag) (extras K tag)
  refine ⟨A,?_⟩
  rw [Outside,same_target]
  exact ⟨rep,cert,no,fun n => (promise _ _).1,fun n => (promise _ _).2.1,degree A,
    Guarded.both_labels (A:=panels A) absent,absent,
    fun e => absent (SigmaP_subset_PH 2 (Shores.upper e).1),fail,all⟩

/-- An ordinary promise bit can be answered by a total ordinary
second-level language, namely onSide true. Give that very language
as an extra oracle. This still fails for the matching problem. -/
def Transfer (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, Field (K i)]
    (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :=
  ∀ A : Data K, Relative.fast (ExtraOracle.plus (full i U tag A) (Shores.onSide true)) (target A)

theorem no_transfer (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    ¬ Transfer K i U tag := by
  obtain ⟨A,_,_,_,_,_,_,_,_,_,_,all⟩ := coexist (K:=K) i U tag
  exact fun give => all _ (SigmaP_subset_PH 2 (Shores.side_upper true)) (give A)

theorem exit_iff (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    (Shores.Direction → Transfer K i U tag) ↔ P ≠ NP :=
  ⟨fun send eq => no_transfer i U tag (send (Shores.direction_iff.mpr eq)),
   fun ne solve => (ne (Shores.direction_iff.mp solve)).elim⟩

end
end BarrierRoundTrip.Paired
#print axioms BarrierRoundTrip.Paired.access
#print axioms BarrierRoundTrip.Paired.same_target
#print axioms BarrierRoundTrip.Paired.coexist
#print axioms BarrierRoundTrip.Paired.no_transfer
#print axioms BarrierRoundTrip.Paired.exit_iff
