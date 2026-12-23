import CubeSecondPolicy

/-! Same public page, same number of gates, same cost, same answer to
every original check. An AND or OR with equal inputs copies the last
wire. These two implementations differ only in that gate's opcode. -/
namespace KnotRoundTrip.Next.Saturation.Copy
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ CoastlineQ.Own CoastlineQ.Quant Coast.Native
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {w j pad : ℕ} {M : TM j} {C : RawCircuit} {a b : Bool}

def op (b : Bool) := if b then AndOrOp.and else AndOrOp.or
def tail (b : Bool) (i : ℕ) : RawGate := ⟨op b,i,i,false,false⟩
def wrap (w : ℕ) (C : RawCircuit) (b : Bool) :=
  C ++ [tail b (w+C.length-1)]

theorem law (wf : C.WellFormed w) (x : W) (l : x.length=w) (b : Bool) :
    (wrap w C b).TopologicallyWellFormed w ∧
    Binary.observe (wrap w C b) x=Binary.observe C x := by
  subst w
  have g := (NativeJoin.push (op b) false false (Wire.base_pin wf) (Wire.base_pin wf)).2
  let j := x.length+C.length-1
  have idem (v : Bool) : (tail b j).eval v v=v := by cases b <;> cases v <;> rfl
  change NativeJoin.stores (wrap x.length C b) x (x.length+C.length)
    ((tail b j).eval (Binary.observe C x) (Binary.observe C x)) at g
  rw [idem] at g
  exact ⟨Wire.top_of_pin g,by rw [Binary.observe,wrap,NativeJoin.output g];rfl⟩

theorem wf (v : C.WellFormed w) (b : Bool) : (wrap w C b).WellFormed w :=
  ⟨by simp [wrap],(law v (List.replicate w false) List.length_replicate b).1⟩

theorem length (w : ℕ) (C : RawCircuit) (b : Bool) :
    (wrap w C b).length=C.length+1 := by simp [wrap]

theorem all_tests (v : C.WellFormed (width (Shore.span M pad))) (b : Bool) (r : W) :
    demand (Shore.page M pad) (wrap (width (Shore.span M pad)) C b).encode r ↔
      demand (Shore.page M pad) C.encode r := by
  let P := Select.packet M pad
  have equal : inv P (wrap (width P.w) C b)=inv P C := by
    funext t m a u
    exact (law v _ (Coast.Native.fixed (raw:=P.D) (w:=P.w) (t:=t) m a u) b).2
  refine (Head.test_iff M pad _ _).trans (Iff.trans ?_ (Head.test_iff M pad _ _).symm)
  change (testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P (wrap (width P.w) C b)) r=true) ↔
    testTrialBits P.D.toTM P.cfg P.d P.w P.state (inv P C) r=true
  rw [equal]

def stem (C : RawCircuit) := NatCode.encode (C.length+1) ++ C.flatMap RawGate.encode
def endBits (i : ℕ) := [false,false] ++ NatCode.encode i ++ NatCode.encode i

theorem printed (w : ℕ) (C : RawCircuit) (b : Bool) :
    (wrap w C b).encode=stem C ++ (b :: endBits (w+C.length-1)) := by
  rw [RawCircuit.encode,length]
  cases b <;> simp [stem,wrap,endBits,tail,op,RawGate.encode,RawGate.opBit,List.append_assoc]

theorem one (w : ℕ) (C : RawCircuit) :
    Needle.Flip (wrap w C false).encode (wrap w C true).encode (stem C).length := by
  rw [printed,printed,Needle.Flip]
  refine ⟨by simp,by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,
    by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl,fun i hi => ?_⟩
  by_cases before : i < (stem C).length
  · rw [List.getElem?_append_left before,List.getElem?_append_left before]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    show i-(stem C).length = (i-(stem C).length-1)+1 by omega]
  rfl

def index (w : ℕ) (z : W) :=
  z.length - (2*(w+Wire.digits z-2)+5)
def read (p z : W) := z[index (width (2*p.length+3)) z]?.getD false

theorem select (w : ℕ) (C : RawCircuit) (b : Bool) :
    let z := (wrap w C b).encode
    z[index w z]?=some b := by
  dsimp only
  rw [index,Wire.header,length,printed]
  have e : (stem C ++ b::endBits (w+C.length-1)).length -
      (2*(w+(C.length+1)-2)+5) = (stem C).length := by
    simp only [endBits,NatCode.encode,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil]
    omega
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem read_fp : FPPred (fun z => read (pairFst z) (pairSnd z)=true) := by
  have w := ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)
  have width := ((UnaryFn.const 7).mul w).add (UnaryFn.const 6)
  have j := (width.add (Wire.count_fp pairSnd_mem_FP)).sub (UnaryFn.const 2)
  have k := (UnaryFn.length pairSnd_mem_FP).sub (((UnaryFn.const 2).mul j).add (UnaryFn.const 5))
  exact FPPred.getBit pairSnd_mem_FP k

end
end KnotRoundTrip.Next.Saturation.Copy
