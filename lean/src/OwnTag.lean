import OwnCylinder

/-! Portable labels. The input contains four short big-endian
fields before an arbitrary continuation and the mandatory last bit.
No program needs to know its own state number. -/
namespace CoastlineQ.Own.Tag
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next.Coast.Native (Bits Addr Ink)
open scoped Classical
noncomputable section

structure Label where
  time : ℕ
  state : ℕ
  inp : ℕ
  work : ℕ

def pack (v : ℕ) := Nat.toBits v.size v

def write (l : Label) (y : Bits) :=
  pair (pack l.time) (pair (pack l.state) (pair (pack l.inp) (pair (pack l.work) y)))

def fee (l : Label) := 2*(l.time.size+l.state.size+l.inp.size+l.work.size)+8

theorem size (l : Label) (y : Bits) : (write l y).length=fee l+y.length := by
  simp only [write,pair_length,pack,Nat.length_toBits,fee];omega

def row (w : ℕ) (l : Label) : Bits :=
  [true,false] ++ Nat.toBits w l.time ++ Nat.toBits w l.state ++ Nat.toBits w l.inp ++
    Nat.toBits w l.work ++ Nat.toBits w 1 ++ [true] ++ Nat.toBits w 1 ++ [false] ++
    Nat.toBits w 0 ++ [false,true,true,true,false,false,false,false]

def render (w : ℕ) (y : Bits) :=
  [true,false] ++ leftPad w (pairFst y) ++ leftPad w (pairFst (pairSnd y)) ++
    leftPad w (pairFst (pairSnd (pairSnd y))) ++
    leftPad w (pairFst (pairSnd (pairSnd (pairSnd y)))) ++
    leftPad w [true] ++ [true] ++ leftPad w [true] ++ [false] ++
    leftPad w [] ++ [false,true,true,true,false,false,false,false]

def select (p : Bits) := render (2*p.length+3) (pairSnd p)

theorem computed : select∈FP := by
  have width : UnaryFn (fun p : Bits => 2*p.length+3) :=
    ((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add (UnaryFn.const 3)
  have a := pairSnd_mem_FP
  have b := mem_FP_comp a pairSnd_mem_FP
  have c := mem_FP_comp b pairSnd_mem_FP
  have d := mem_FP_comp c pairSnd_mem_FP
  have first := Cobham.appendFn_mem_FP (constFn_mem_FP [true,false])
    (leftPad_mem_FP width (mem_FP_comp a pairFst_mem_FP))
  have second := Cobham.appendFn_mem_FP first (leftPad_mem_FP width (mem_FP_comp b pairFst_mem_FP))
  have third := Cobham.appendFn_mem_FP second (leftPad_mem_FP width (mem_FP_comp c pairFst_mem_FP))
  have fourth := Cobham.appendFn_mem_FP third (leftPad_mem_FP width (mem_FP_comp d pairFst_mem_FP))
  have one := leftPad_mem_FP width (constFn_mem_FP [true])
  have addr := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP fourth one)
      (constFn_mem_FP [true])) one) (constFn_mem_FP [false])
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP addr (leftPad_mem_FP width (constFn_mem_FP [])))
    (constFn_mem_FP [false,true,true,true,false,false,false,false])

variable {w : ℕ}

theorem fill (v : ℕ) (h : v.size≤w) : leftPad w (pack v)=Nat.toBits w v := by
  rw [pack,leftPad_toBits _ (by rw [Nat.length_toBits];exact h),Nat.fromBits_toBits (Nat.lt_size_self _)]

theorem produced (l : Label) (u y : Bits) (small : fee l≤w) :
    render w (write l y)=row w l ∧ (pair u (write l y)).length=2*u.length+2+fee l+y.length := by
  unfold fee at small
  have a : leftPad w [true]=Nat.toBits w 1 := leftPad_toBits _ (by simp;omega)
  have b : leftPad w []=Nat.toBits w 0 := leftPad_toBits _ (by simp)
  refine ⟨?_,by rw [pair_length,size];omega⟩
  simp only [render,write,pairFst_pair,pairSnd_pair,a,b,row,
    fill l.time (by omega : l.time.size≤w),fill l.state (by omega : l.state.size≤w),
    fill l.inp (by omega : l.inp.size≤w),fill l.work (by omega : l.work.size≤w)]

theorem length (w : ℕ) (l : Label) :
    (row w l).length=KnotRoundTrip.Next.Coast.Native.trialBitLength 2 w := by
  simp only [row,List.length_append,List.length_cons,List.length_nil,Nat.length_toBits,
    KnotRoundTrip.Next.Coast.Native.trialBitLength]
  omega

end
end CoastlineQ.Own.Tag
#print axioms CoastlineQ.Own.Tag.computed
#print axioms CoastlineQ.Own.Tag.produced
