import JointPorts
import MatchingCodec
import OpenReturn
import ProofExit

/-! One external example for the open and closed sides. Both low-degree
polynomial interfaces query the same hidden input. The ordinary complete
language of isolated vertices may even be used as a side oracle. -/
namespace BarrierRoundTrip.Matching
open Complexity Joint
open MvPolynomial
open scoped Classical
noncomputable section
variable {ι : Type} {K : ι → Type} [∀ i, Fintype (K i)] [∀ i, Field (K i)]

def full (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :=
  read (rich i U (Guarded.codec K tag) (parse K tag)) A

theorem access (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :
    (∀ z, full i U tag A (true::z) = Guarded.base i (panels A) (true::z)) ∧
    (∀ z, full i U tag A (false::false::z) = U z) ∧
    (∀ p : Guarded.Packet K, full i U tag A (false::true::false::p.word tag) =
      Guarded.binary (K p.i) (eval p.x (Guarded.ext (panels A) p.n p.i)) p.j) ∧
    (∀ p : Packet K, full i U tag A (false::true::true::p.word tag) =
      Guarded.binary (K p.i) (eval p.x (ext A p.n p.i)) p.j) := by
  obtain ⟨r,u,a,b⟩ := wiring i U (Guarded.codec K tag) (parse K tag) A
  exact ⟨r,u,fun p => a _ p.asRequest (Guarded.encode_packet tag p),
    fun p => (b _).trans (decode tag A p)⟩

def outside (i : ι) (U : BooleanOracle) (tag : ι ↪ W) (A : Data K) :=
  let B := Guarded.base i (panels A)
  let L := goal A
  let C := full i U tag A
  AccessGap.represents B L ∧ Relative.both B L ∧ ¬Relative.fast B L ∧ L ∉ PH ∧
    ¬Relative.fast C L ∧ (∀ H ∈ PH, ¬Relative.fast (ExtraOracle.plus C H) L) ∧
    (∀ x : W, x ∈ L ↔ hole (A x.length).bit (A x.length).key) ∧
    (∀ n j r, degreeOf r (Guarded.ext (panels A) n j) ≤ 2) ∧
    (∀ n j r, degreeOf r (ext A n j) ≤ 2) ∧
    (∀ b, Guarded.cellWord B b ∉ P) ∧
    (∀ b N, ∃ n ≥ N, (A n).bit=b) ∧
    (∀ T, Static.Complete T → (¬ L ≤ₚ T) ∧ ¬Relative.fast (ExtraOracle.plus C T) L)

theorem coexist (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    ∃ A : Data K, outside i U tag A := by
  obtain ⟨A,rep,cert,raw,out,fail,even⟩ :=
    Joint.common i U (Guarded.codec K tag) (parse K tag)
  refine ⟨A,rep,cert,raw,out,fail,even,?_,Guarded.degree _,bounded A,
    Guarded.neither i (panels A) out,Guarded.both_labels (A:=panels A) out,?_⟩
  · exact fun _ => (accepted _ _).symm
  · intro T complete
    exact ⟨fun red => out (SigmaP_subset_PH 2 (Static.backward red complete.1)),
      even T (SigmaP_subset_PH 2 complete.1)⟩

/-- The attempted export need only solve the label of the open matching
with all listed assistance. This already fails, even with no premise
about the ordinary P versus NP question. -/
def Export (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, Field (K i)]
    (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :=
  ∀ A : Data K,
    Relative.fast (ExtraOracle.plus (full i U tag A) Stars.isolated)
      {x : W | hole (A x.length).bit (A x.length).key}

theorem blocked (i : ι) (U : BooleanOracle) (tag : ι ↪ W) : ¬Export K i U tag := by
  obtain ⟨A,_,_,_,_,_,all,same,_⟩ := coexist (K:=K) i U tag
  intro send
  have bad := all _ (SigmaP_subset_PH 2 Stars.complete.1)
  have eq : goal A = {x : W | hole (A x.length).bit (A x.length).key} := Set.ext same
  rw [eq] at bad
  exact bad (send A)

theorem strength (i : ι) (U : BooleanOracle) (tag : ι ↪ W) :
    (Static.RoundTrip → Export K i U tag) ↔ P ≠ NP := by
  rw [Static.roundtrip_iff]
  exact ⟨fun lift eq => blocked i U tag (lift eq),fun ne eq => (ne eq).elim⟩

end
end BarrierRoundTrip.Matching

#print axioms BarrierRoundTrip.Matching.access
#print axioms BarrierRoundTrip.Matching.coexist
#print axioms BarrierRoundTrip.Matching.blocked
#print axioms BarrierRoundTrip.Matching.strength
