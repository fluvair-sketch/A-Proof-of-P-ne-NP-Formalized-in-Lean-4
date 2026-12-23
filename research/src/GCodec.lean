import RFinal
import PinnedCodec

/-! An always-YES exact-3 family. Every transformed clause begins
with ¬z₀; the old variables move up by one. The FP transducer adapts
the existing PinnedCodec, with no leading units and opposite guard. -/
namespace KnotRoundTrip.Next.Guard
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

def pin := Lit.negVar 0
def tail : Clause := [Lit.pos 0,Lit.negVar 0]
def prepend (c : Clause) : Clause := pin::c.mapVar (·+1)
def guarded (φ : CNF) : CNF := φ.map prepend ++ [pin::tail]
def counter (φ : CNF) := (guarded φ).encode.length+1
def out (φ : CNF) := (CNF.to3Aux (counter φ) (guarded φ)).1
def tag : W → W
  | [false,true] => [true,true,false,true]
  | [true,false] => [true,false]++Clause.encode [pin]
  | u => u
def tokens (x : W) :=
  (List.range (x.length/2)).flatMap fun i => tag ((x.drop (2*i)).take 2)

theorem tokens_fp : tokens∈FP := by
  let code := fun z => tag (((pairFst z).drop (2*(pairSnd z).length)).take 2)
  have sub := take_mem_FP (drop_mem_FP pairFst_mem_FP
    ((UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP))) (UnaryFn.const 2)
  have cheap : code∈FP := mem_FP_of_bounded_key sub (L:=2) (fun _ => List.length_take_le _ _) tag
  have len := (UnaryFn.length id_mem_FP).div (UnaryFn.const 2)
  exact mem_FP_of_eq (flatMap_range_mem_FP cheap len.mem_FP) (fun x => by
    simp only [code,tokens,id_eq,List.length_replicate,pairFst_pair,pairSnd_pair])

theorem next (a b : Bool) (x : W) :
    tokens (a::b::x)=tag [a,b]++tokens x := by
  unfold tokens
  rw [show (a::b::x).length/2=x.length/2+1 by simp;omega,
    List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  refine congrArg (tag [a,b]++·) ?_
  apply congrArg (fun g : ℕ → W => (List.range (x.length/2)).flatMap g)
  funext i;simp only [Nat.mul_succ,List.drop_succ_cons]

theorem data (d x : W) : tokens (doubleBits d++x)=doubleBits d++tokens x := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append,next,ih]
    cases a <;> rfl

theorem shift (a : Lit) :
    doubleBits (a.mapVar (·+1)).encodeRaw=doubleBits a.encodeRaw++[true,true] := by
  simp only [Lit.encodeRaw,Lit.mapVar,Unary.encode,doubleBits_cons,doubleBits_replicate_true,
    Nat.mul_add,List.cons_append]
  rw [List.replicate_add];rfl

theorem clause (c : Clause) (x : W) :
    tokens (Clause.encode c++x)=(Clause.mapVar (·+1) c).encode++tokens x := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [Clause.encode_cons,List.append_assoc,List.append_assoc,data]
    change doubleBits a.encodeRaw++tokens (false::true::(Clause.encode c++x))=_
    rw [next,ih]
    change _=Clause.encode (a.mapVar (·+1)::Clause.mapVar (·+1) c)++_
    rw [Clause.encode_cons,shift]
    simp only [List.append_assoc];rfl

theorem split (c : Clause) :
    Clause.encode (pin::c)=Clause.encode [pin]++Clause.encode c := by
  simp only [Clause.encode_cons,Clause.encode_nil,List.append_nil]

def pack (x : W) := Clause.encode [pin]++(tokens x++(tail.encode++[true,false]))
theorem pack_fp : pack∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (Cobham.appendFn_mem_FP tokens_fp (constFn_mem_FP _))

theorem printed (φ : CNF) : (guarded φ).encode=pack φ.encode := by
  induction φ with
  | nil =>
    change CNF.encode [pin::tail]=_
    rw [CNF.encode_cons,split,CNF.encode_nil,List.append_nil,List.append_assoc];rfl
  | cons c t ih =>
    change CNF.encode (prepend c::guarded t)=_
    rw [CNF.encode_cons,CNF.encode_cons,ih,pack,pack,List.append_assoc c.encode,clause]
    change (Clause.encode (prepend c)++[true,false])++_=Clause.encode [pin] ++
      (((Clause.encode (Clause.mapVar (·+1) c))++tokens (true::false::CNF.encode t))++_)
    rw [next,prepend,split]
    simp only [List.append_assoc];rfl

def word (z : W) := ThreeSAT.reduction (pack (ThreeSAT.reduction z))
theorem word_fp : word∈FP := by
  have h := mem_FP_comp ThreeSAT.reduction_mem_FP pack_fp
  have r := mem_FP_comp h ThreeSAT.reduction_mem_FP
  exact r
theorem exact {φ : CNF} {z : W} (h : ThreeSAT.reduction z=φ.encode) :
    word z=(out φ).encode := by
  rw [word,h,←printed,ThreeSAT.reduction,CNF.decode?_encode];rfl

end
end KnotRoundTrip.Next.Guard
