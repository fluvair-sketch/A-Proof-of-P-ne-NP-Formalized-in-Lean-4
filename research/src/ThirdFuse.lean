import ThirdNative
import Complexitylib.Circuits.Encoding.Internal.Codec
import Complexitylib.Circuits.Encoding.Internal.Fragment

/-! A literal AND appended to one common RawCircuit. No rebasing
of pre-existing wire numbers. Count both unary parents and the
extra unary gate-count bit. The same gate is used for all rows. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

def cap (i j : ℕ) : RawGate := ⟨.and,i,j,false,false⟩
def fuse (C : RawCircuit) (i j : ℕ) : RawCircuit := C++[cap i j]
def pin (C : RawCircuit) (i : ℕ) (x : List Bool) : Bool :=
  ((C.evalAux? x.toArray).bind (fun s => s[i]?)).getD false

theorem price (C : RawCircuit) (i j : ℕ) :
    (fuse C i j).encode.length=C.encode.length+i+j+6 := by
  simp only [fuse,RawCircuit.encode,List.length_append,List.length_cons,List.length_nil,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,NatCode.encode,List.length_replicate]
  rw [RawGate.encode]
  simp only [NatCode.encode,cap,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem canonical (C : RawCircuit) (i j : ℕ) :
    RawCircuit.decode? (fuse C i j).encode=some (fuse C i j) :=
  (RawCircuit.decode?_eq_some_iff_internal _ _).mpr rfl

theorem value (C : RawCircuit) (i j : ℕ) (x : List Bool) :
    ((fuse C i j).eval? x).getD false=(pin C i x && pin C j x) := by
  have ne : (C++[cap i j]).isEmpty=false := by simp
  unfold pin fuse RawCircuit.eval?
  rw [ne]
  simp only [Bool.false_eq_true,ite_false,List.length_append,List.length_cons,List.length_nil,
    RawCircuit.evalAux?_append_internal]
  cases e : C.evalAux? x.toArray with
  | none => simp
  | some s =>
    have size : x.length+(C.length+(0+1))-1=s.size := by
      rw [RawCircuit.evalAux?_size e]
      simp
    simp only [Option.bind_some,RawCircuit.evalAux?,cap]
    cases l : s[i]? with
    | none => simp
    | some a =>
      cases r : s[j]? with
      | none => simp
      | some b =>
        change ((s.push ((cap i j).eval a b))[x.length+(C.length+(0+1))-1]?).getD false=(a && b)
        rw [size,Array.getElem?_push,ite_eq_left rfl]
        cases a <;> cases b <;> rfl

variable {k : ℕ} (D : TMDesc) (w : ℕ) (C : RawCircuit) (i j : ℕ)
def arm (D : TMDesc) (w : ℕ) (C : RawCircuit) (i : ℕ) : BoolInv k D.toTM.Q :=
  fun t m a v => pin C i (keepTypedQuery w (typedInvHeader D w t m) a v)

theorem function :
    invariantOfCode (k:=k) D w (fuse C i j)=meet (arm D w C i) (arm D w C j) := by
  funext t m a v
  exact value _ _ _ _

variable (c : Cfg 1 D.toTM.Q) (d : ℕ) (state : ℕ → Option D.toTM.Q)

/-- Exact interface for a short guard on all original decoded rows.
No test is sampled and no predecessor is replaced by the actual run. -/
def accepts (k : ℕ) (p : List Bool) (G : RawCircuit) :=
  G.encode.length≤p.length^3 ∧
    ∀ r : List Bool, r.length=trialBitLength k w →
      testTrialBits D.toTM c d w state (invariantOfCode (k:=k) D w G) r=true

theorem exact_test (p : List Bool) :
    accepts D w c d state k p (fuse C i j) ↔
    C.encode.length+i+j+6≤p.length^3 ∧
    ∀ r : List Bool, r.length=trialBitLength k w →
      ∀ z : Trial k D.toTM.Q, decodeTrialBits w state r=some z →
        jointRow D.toTM c d (arm D w C i) (arm D w C j) z=true := by
  simp only [accepts,price,function,decoded]

theorem supply (p : List Bool)
    (paid : C.encode.length+i+j+6≤p.length^3)
    (cover : ∀ r : List Bool, r.length=trialBitLength k w →
      ∀ z : Trial k D.toTM.Q, decodeTrialBits w state r=some z →
        covered D.toTM c d (arm D w C i) (arm D w C j) z) :
    ∃ G : RawCircuit, G=fuse C i j ∧ RawCircuit.decode? G.encode=some G ∧
      accepts D w c d state k p G := by
  refine ⟨_,rfl,canonical _ _ _,(exact_test _ _ _ _ _ _ _ _ p).mpr ⟨paid,?_⟩⟩
  intro r len z h
  rw [←trial]
  exact safe _ _ _ _ _ z (cover r len z h)

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.price
#print axioms CoastlineQ.NativeJoin.value
#print axioms CoastlineQ.NativeJoin.exact_test
#print axioms CoastlineQ.NativeJoin.supply
