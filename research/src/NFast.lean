import NOffset
import XCrown

/-! One global FP control, using only the printed source and the
queried address. It checks all at most |x|+1 small dimension guesses.
Every release has an independently verified larger candidate, or the
queried address itself failed the public candidate test. -/
namespace KnotRoundTrip.Next.Fan
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public Built candidate leading)
open Register (Gate)
open Plain (sound price)
open scoped Classical
noncomputable section
variable {n : ℕ} {x y : W}

def loc (n j : ℕ) := offset n 0 (beginAt n) j
def readData (x : W) (n : ℕ) := (List.range n).map (fun j => Assignment.get x (loc n j))
def predict (x : W) (n : ℕ) :=
  Shape.encode (Shores.span x) (true::(readData x n ++ List.replicate (x.length-n) true))

theorem location_fp {u v : W → ℕ} (a : UnaryFn u) (b : UnaryFn v) :
    UnaryFn (fun z => loc (u z) (v z)) := by
  have k := (((UnaryFn.const 10).mul (a.pow_const 2)).add
    ((UnaryFn.const 76).mul a)).add (UnaryFn.const 39)
  have d := (((UnaryFn.const 62).add ((UnaryFn.const 2).mul a)).add
    (UnaryFn.const (4*0))).add ((UnaryFn.const 8).mul k)
  exact ((b.mul d).add ((UnaryFn.const 10).mul (b.pow_const 2))).add (UnaryFn.const 4)

theorem quick {X : W → W} {u : W → ℕ} (f : X∈FP) (p : UnaryFn u) :
    (fun z => predict (X z) (u z)) ∈ FP := by
  have v : (fun z => readData (X z) (u z)) ∈ FP := by
    have k := getBit_mem_FP (mem_FP_comp pairFst_mem_FP f) (location_fp p.lift UnaryFn.index)
    unfold readData
    apply bitwise_mem_FP p.mem_FP k
    intro x i
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,Assignment.get]
  exact Carrier.address_fp f (Cobham.appendFn_mem_FP (constFn_mem_FP [true])
      (Cobham.appendFn_mem_FP v (((UnaryFn.length f).sub p).replicate_mem_FP true)))

theorem predicted (r : Rule n) : predict (panel r) n=code r.value := by
  have u : readData (panel r) n=List.ofFn r.value := by
    apply List.ext_getElem (by simp [readData])
    intro j _ h
    have l : j<n := by simpa using h
    simp only [readData,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact formula_scan r ⟨j,l⟩
  have len : Shores.span (panel r)=2*(n+1+rest n)+4 := by
    rw [Shores.span,long,(room n).1];omega
  rw [predict,u,code,column,fill,List.ofFn_succ,len,long,aug]
  simp only [Fin.cons_zero,List.cons_append]
  rfl

def beaten (x a : W) := ∃ i < x.length+1, candidate x (predict x i) ∧ leading a (predict x i)
def scan : Gate := fun x a => decide (candidate x a ∧ ¬beaten x a)

theorem scan_fp : Public scan := by
  have j := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have p := quick j UnaryFn.index
  have q := (Thread.candidate_fp j p).and
    (Thread.leading_fp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) p)
  have r : FPPred (fun z => beaten (pairFst z) (pairSnd z)) := by
    apply (FPPred.exists_lt ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)) q).of_iff
    intro z
    simp only [beaten,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  exact ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and r.not).of_iff
    (fun _ => decide_eq_true_iff.symm)

theorem scan_safe (b : Built x y) : sound x y (scan x) := by
  intro a m h
  apply (b.2.2 a ((b.2.1 _).mpr (Thread.allowed.mp m))).mpr
  intro top
  refine of_decide_eq_false h ⟨top.1,?_⟩
  rintro ⟨j,_,k,v⟩
  exact not_lt_of_ge (top.2 _ k) ((Thread.leading_iff _ _ v.1).mp v)

theorem right (r : Rule n) (b : Built (panel r) y) :
    Plain.matching (panel r) y (scan (panel r)) := by
  intro a m
  apply Bool.eq_iff_iff.mpr
  rw [Thread.marked,decide_eq_true_iff]
  refine ⟨?_,fun h => Plain.says_no b h _ (scan_safe b)⟩
  intro h
  obtain ⟨c,t⟩ := of_decide_eq_true h
  have max := highest r
  have l : n<(panel r).length+1 := by
    have := too_large n
    rw [long];omega
  have u : code r.value≤a := le_of_not_gt fun lt => t
    ⟨n,l,by rw [predicted];exact ⟨max.1,(Thread.leading_iff _ _ (c.1.trans max.1.1.symm)).mpr lt⟩⟩
  exact (Thread.singleton b ((Thread.missing b _).mpr max) _).mpr (le_antisymm (max.2 _ c) u)

theorem contrast (r : Rule n) (b : Built (panel r) y) :
    price (panel r) y (scan (panel r))=1 ∧
    ∀ i, TwistWord.gain (panel r) y scan i=0 ∧
      Brunnian.groupWord (TwistWord.whole (panel r) y scan i)=1 := by
  have m := right r b
  have u := TwistWord.of_match (g:=fun _ => y) (d:=scan) (x:=panel r) b m ((ThreeSAT.mem_language_iff_witness _).mpr
    ⟨[],Guard.empty (source r)⟩)
  exact ⟨((Plain.tight b _).mpr m).2,fun i => ⟨(u.2 i).2.1,(u.2 i).1⟩⟩

end
end KnotRoundTrip.Next.Fan
