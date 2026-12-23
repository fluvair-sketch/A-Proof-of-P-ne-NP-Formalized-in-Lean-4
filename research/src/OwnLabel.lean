import OwnTagRead
import OwnFinishBound
import OwnSelectProof

/-! Two labels occupying ordinary free bits of a self-packet.
The decider reads labels as data and need not identify itself.
A label is trusted only in the external existence proof. -/
namespace CoastlineQ.Own.Tag
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
open Coast.Native (Bits query format typedInvHeader keepAddressBits initialValueBits)
open scoped Classical
noncomputable section

def strip (y : Bits) := pairSnd (pairSnd (pairSnd (pairSnd y)))

theorem drop (l : Label) (y : Bits) : strip (write l y)=y := by
  simp only [strip,write,pairSnd_pair]

def sensor (w : ℕ) (y : Bits) :=
  leftPad w (pairFst y) ++ leftPad w (pairFst (pairSnd y)) ++
    leftPad w (pairFst (pairSnd (pairSnd y))) ++
    leftPad w (pairFst (pairSnd (pairSnd (pairSnd y)))) ++
    leftPad w [true] ++
    ((false::leftPad w (pairFst (strip y))) ++
     (false::leftPad w (pairFst (pairSnd (pairSnd (pairSnd y)))))) ++
    [false,false,false,true]

def probe (p : Bits) := sensor (2*p.length+3) (strip (pairSnd p))

theorem strip_fp : strip∈FP := mem_FP_comp
  (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP) pairSnd_mem_FP

theorem probe_fp : probe∈FP := by
  have width : UnaryFn (fun p : Bits => 2*p.length+3) :=
    ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 3)
  have a := mem_FP_comp pairSnd_mem_FP strip_fp
  have b := mem_FP_comp a pairSnd_mem_FP
  have c := mem_FP_comp b pairSnd_mem_FP
  have d := mem_FP_comp c pairSnd_mem_FP
  have t := leftPad_mem_FP width (mem_FP_comp a pairFst_mem_FP)
  have s := leftPad_mem_FP width (mem_FP_comp b pairFst_mem_FP)
  have i := leftPad_mem_FP width (mem_FP_comp c pairFst_mem_FP)
  have h := leftPad_mem_FP width (mem_FP_comp d pairFst_mem_FP)
  have l := leftPad_mem_FP width (mem_FP_comp (mem_FP_comp a strip_fp) pairFst_mem_FP)
  have header := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP t s) i) h)
      (leftPad_mem_FP width (constFn_mem_FP [true]))
  have wh := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) h
  have wl := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) l
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP header (Cobham.appendFn_mem_FP wl wh))
    (constFn_mem_FP [false,false,false,true])

variable {j : ℕ} (A : TM j)

def finish (t : ℕ) : Label :=
  ⟨t,(machine A).toTM.qhalt.val,Park.origin A,3*j+3⟩
def start (t : ℕ) : Label :=
  ⟨t-5,(zones A).readHi.val,Park.origin A,verdictAddr j⟩
def payload (t : ℕ) (y : Bits) :=
  write (finish A t) (write (start A t) (pair (pack (3*j+3)) y))
def cost (t : ℕ) := fee (finish A t)+fee (start A t)+2*(3*j+3).size+2

theorem size_payload (t : ℕ) (y : Bits) :
    (payload A t y).length=cost A t+y.length := by
  rw [payload,size,size,pair_length,pack,Nat.length_toBits,cost];omega

theorem sensor_hit (t : ℕ) (y : Bits) {w : ℕ} (small : cost A t≤w) :
    sensor w (write (start A t) (pair (pack (3*j+3)) y))=
      query (machine A) w (t-5) (Park.header A) (high (verdictAddr j)) ink := by
  have a : fee (start A t)≤w := by unfold cost at small;omega
  have l : (3*j+3).size≤w := by unfold cost at small;omega
  unfold fee at a
  have o : leftPad w [true]=Nat.toBits w 1 := leftPad_toBits _ (by simp;omega)
  rw [sensor,drop,format]
  simp only [write,pairFst_pair,pairSnd_pair,o,
    fill (start A t).time (by omega : (start A t).time.size≤w),
    fill (start A t).state (by omega : (start A t).state.size≤w),
    fill (start A t).inp (by omega : (start A t).inp.size≤w),
    fill (start A t).work (by omega : (start A t).work.size≤w),fill _ l]
  rfl

theorem labels (t : ℕ) (y : Bits) (n : ℕ) (h : cost A t≤n)
    (len : (pair (Cylinder.desc A) (payload A t y)).length=n) :
    let z := pair (Cylinder.desc A) (payload A t y)
    select z=row (2*n+3) (finish A t) ∧
      probe z=query (machine A) (2*n+3) (t-5) (Park.header A) (high (verdictAddr j)) ink := by
  dsimp only
  rw [select,probe,len,pairSnd_pair,payload,drop]
  constructor
  · refine (produced _ [] _ ?_).1
    unfold cost at h;omega
  exact sensor_hit A t _ (by omega)

theorem fit {w t : ℕ} (small : cost A t≤w) : Fits w (finish A t) := by
  unfold cost fee at small
  unfold Fits
  exact ⟨Nat.size_le.mp (by omega),Nat.size_le.mp (by omega),Nat.size_le.mp (by omega),
    Nat.size_le.mp (by omega),by omega⟩

end
end CoastlineQ.Own.Tag
#print axioms CoastlineQ.Own.Tag.probe_fp
#print axioms CoastlineQ.Own.Tag.labels
#print axioms CoastlineQ.Own.Tag.fit
