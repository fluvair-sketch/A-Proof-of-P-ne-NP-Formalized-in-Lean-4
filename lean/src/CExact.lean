import CMax

/-! An exact P control: one global, sound public gate. It attains
price 1 on every input in the Peak family, without knowing an answer
in advance, using a decoded literal and a verified candidate. -/
namespace KnotRoundTrip.Next.Peak
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (candidate best Public ports Built)
open Plain (price sound matching)
open Stars (W)
open VerifierLift.Public (force)
open scoped Classical
noncomputable section
variable {n : ℕ}

def loc (x : W) := 2*(pairFst x).length
def prediction (x : W) :=
  List.replicate (loc x) true ++ false::List.replicate (Shores.span x-(loc x+1)) true

theorem loc_fp : UnaryFn loc := (UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)
theorem predict_fp : prediction ∈ FP :=
  Cobham.appendFn_mem_FP (loc_fp.replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      ((Shores.span_fp.sub (loc_fp.add (UnaryFn.const 1))).replicate_mem_FP true))

theorem from_header (i : Fin n) : (pairFst (source i)).length=i.val+1 := by
  let t : Lit := ⟨false,i.val⟩
  let z := Clause.encode [t,t] ++ [true,false] ++ CNF.encode [Needle.capClause (n-i.val)]
  have e : source i=pair t.encodeRaw z := by
    change ((SAT.doubleBits t.encodeRaw ++ [false,true] ++ Clause.encode [t,t]) ++
      [true,false] ++ CNF.encode [Needle.capClause (n-i.val)])=_
    simp only [pair,delimit,z,SAT.doubleBits,List.append_assoc]
  rw [e,pairFst_pair,Lit.encodeRaw_length]

theorem exact (i : Fin n) : prediction (source i)=addr i := by
  have v : loc (source i)=2*i.val+2 := by rw [loc,from_header];omega
  rw [prediction,shape,v,Shores.span,length]
  rfl

def refusal (x a : W) : Bool :=
  decide (candidate x a ∧ ¬(candidate x (prediction x) ∧ Thread.leading a (prediction x)))

theorem public_gate : Public refusal := by
  have p := mem_FP_comp pairFst_mem_FP predict_fp
  exact ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).and
    ((Thread.candidate_fp pairFst_mem_FP p).and
    (Thread.leading_fp pairSnd_mem_FP p)).not).of_iff (fun _ => decide_eq_true_iff.symm)

theorem at_top {x h : W} (m : best x h) : refusal x h=true := by
  apply decide_eq_true
  refine ⟨m.1,fun t => ?_⟩
  have lt := (Thread.leading_iff _ _ (m.1.1.trans t.1.1.symm)).mp t.2
  exact (not_lt_of_ge (m.2 _ t.1)) lt

theorem globally {x y : W} (b : Built x y) : sound x y (refusal x) := by
  intro a mem no
  have v := (b.2.1 _).mpr (Thread.allowed.mp mem)
  exact (b.2.2 a v).mpr fun m => Bool.false_ne_true (no.symm.trans (at_top m))

theorem one (i : Fin n) {y : W} (b : Built (source i) y) :
    price (source i) y (refusal (source i))=1 := by
  apply ((Plain.tight b _).mpr _).2
  intro a _
  apply Bool.eq_iff_iff.mpr
  rw [Thread.marked,decide_eq_true_eq,Thread.missing b]
  refine ⟨fun h => ?_,at_top⟩
  rw [refusal,decide_eq_true_eq,exact] at h
  have t := highest i
  have g : addr i≤a := le_of_not_gt fun l => h.2
    ⟨t.1,(Thread.leading_iff _ _ (h.1.1.trans t.1.1.symm)).mpr l⟩
  exact ⟨h.1,fun w hw => (t.2 _ hw).trans g⟩

/-- The actual cutoff occurs for one single table and one polynomial
clock, even though all probes from the restricted menu will fail. -/
theorem unrestricted :
    ∃ p : PNP.TriangleSimulation.Probe, 0<p.degree ∧
      ∀ n (i j : Fin n), p.answer (tape i j)=if j=i then 1 else 0 := by
  let L : Language := {z | refusal (pairFst z) (pairSnd z)=true}
  have member : L∈P := FPPred.mem_P public_gate
  obtain ⟨p,d,hit⟩ := VerifierLift.Single.engine member
  refine ⟨p,d,fun n i j => ?_⟩
  obtain ⟨g,_,b⟩ := Thread.build
  have m := (Plain.tight (b _) _).mp ⟨globally (b _),one i (b _)⟩
  have e : tape i j ∈ L ↔ j=i := by
    change refusal (pairFst (tape i j)) (pairSnd (tape i j))=true ↔ _
    rw [tape,pairFst_pair,pairSnd_pair,m _ (fit i j),Thread.marked,decide_eq_true_eq,hole (b _)]
  simp only [hit,e]

end
end KnotRoundTrip.Next.Peak
