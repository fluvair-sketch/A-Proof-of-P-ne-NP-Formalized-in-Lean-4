import KnotScan
import PairedCone
import VLSingleLaw

/-! One real clause, ten raw prefix bits. Swapping odd tape sites
31 and 35 avoids every 3-strided sample. The last five prefix bits
are arbitrary and identical, not a marker placed at a reading tip. -/
namespace KnotRoundTrip.Next.Pair
open PNP.TriangleSimulation
open Complexity Complexity.SAT
open LivePairs (yes view)
open scoped Classical

def source := (Control.exampleCNF 1).encode
def addr (b : Bool) (s : Word) := [b,false,false,false,!b]++s
def word (b : Bool) (s : Word) := pair source (addr b s)
def ask (b : Bool) (s : Word) : LivePairs.Query := (source,addr b s)
theorem size : source.length=14 := rfl

variable {s : Word}
theorem width (b : Bool) (s : Word) : (addr b s).length=5+s.length := by
  rw [addr,List.length_append];rfl

theorem labels (h : s.length=5) :
    yes (ask true s) ∧ ¬yes (ask false s) := by
  have both := Control.examples 1
  have legal : source∈ThreeSAT.Syntax.language := ((Control.bright_iff _).mp both.1).2
  refine ⟨⟨addr true s,⟨⟨Control.exampleCNF 1,rfl,?_,rfl⟩,legal⟩,List.prefix_rfl⟩,?_⟩
  · change (addr true s).length≤source.length+1
    rw [width,h,size];decide
  · rintro ⟨w,⟨⟨f,code,_,hit⟩,_⟩,u,rfl⟩
    have eq : Control.exampleCNF 1=f := CNF.encode_injective code
    subst f
    exact Bool.false_ne_true hit

theorem odd_only (h : s.length=5) : PairedCone.Alternate (addr false s) (addr true s) := by
  refine ⟨by rw [width,width],by rw [width,h],fun j odd => ?_⟩
  by_cases small : j<5
  · rcases (show j=1 ∨ j=3 by omega) with e|e <;> subst j <;> rfl
  unfold addr
  rw [List.getElem?_append_right (by change 5≤j;omega),
      List.getElem?_append_right (by change 5≤j;omega)]
  rfl

theorem binary (h : s.length=5) : view 2 (ask false s)=view 2 (ask true s) :=
  PairedCone.same source _ _ (odd_only h)

theorem same_counts (s : Word) (v : Bool) :
    (word false s).count v=(word true s).count v := by
  rw [word,word,Scan.packet,Scan.packet,addr,addr,List.count_append,List.count_append]
  cases v <;> rfl

theorem aperture (h : s.length=5) (b : Bool) : (word b s).length=40 := by
  rw [word,pair_length,width,h,size]

theorem overlap (s : Word) (j : ℤ) (a : j≠31) (b : j≠35) :
    symbolAt (word false s) j=symbolAt (word true s) j := by
  cases j with
  | negSucc i => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      have val : Int.ofNat (i+1)=(i:ℤ)+1 := rfl
      have u : i≠30 := by omega
      have v : i≠34 := by omega
      have d : (delimit source).length=30 := rfl
      rw [word,word,pair,pair,symbolAt,symbolAt]
      by_cases l : i<30
      · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),d]
        by_cases e : i-30<5
        · rcases (show i-30=1 ∨ i-30=2 ∨ i-30=3 by omega) with y|y|y <;> rw [y] <;> rfl
        · unfold addr
          rw [List.getElem?_append_right (by change 5 ≤ i-30;omega),
              List.getElem?_append_right (by change 5 ≤ i-30;omega)]
          rfl

def nonlinear (a b : Fin 3) := a*a+b
def seed (j : Fin 5) : Fin 3 := if j=1 then 1 else 0
def probe : Probe := ⟨1,3,⟨nonlinear,seed⟩⟩
def zeros := List.replicate 5 false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem real :
    probe.answer (word false zeros)=1 ∧ probe.answer (word true zeros)=0 := by
  have e : (probe.rolled (word false zeros)).1=[1] ∧
      (probe.rolled (word true zeros)).1=[0] := by decide +kernel
  rw [(probe.rolled_correct _).1,(probe.rolled_correct _).1] at e
  simpa only [List.cons.injEq,and_true] using e

theorem separated :
    ∀ k≥3, view k (ask false zeros)≠view k (ask true zeros) := by
  intro k hi eq
  have p : probe∈inventory k := mem_inventory.mpr (by
    change (0<1 ∧ 1≤k) ∧ 0<3 ∧ 3≤k;omega)
  obtain ⟨read,at'⟩ := signature_component p
  have z := (at' (word false zeros)).symm.trans ((congrArg read eq).trans (at' (word true zeros)))
  rw [real.1,real.2] at z
  contradiction

theorem not_knot_rule :
    (∀ x y z, nonlinear x y=nonlinear x z → y=z) ∧
    nonlinear 1 1≠1 ∧
    nonlinear 1 (nonlinear 0 0) ≠ nonlinear (nonlinear 1 0) (nonlinear 1 0) := by
  decide +kernel

end KnotRoundTrip.Next.Pair
