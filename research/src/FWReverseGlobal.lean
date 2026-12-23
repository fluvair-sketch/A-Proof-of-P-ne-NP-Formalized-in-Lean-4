import FWReverseFold

/-! Evaluate the four-address test on the previous conditional terminal
    archive. The same source reader answers the original SAT query and
    both reversed queries. Their arguments remain distinct. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

open KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open PNP.Weaving (Supply)
open PNP.Replay (Slot)
open Pairs (Input)
open _root_.Weave.OddCube (Corner origin)
open Parity (query reject Window joint)
open SolverImage (pick)

theorem read_target (rev : Return C X) (s : Supply) (u : Addr m) :
    SelfRecognition.reply s.reader X u=(label C).target u ∧
    ((label C).target u=1 ↔ s.reader.answers X (ask u)=true) ∧
    ((label C).target u=1 ↔ pick s.reader X (parent u)≠pick s.reader X (reserve u)) :=
  ⟨congrFun (SelfRecognition.exact_reply s.correct rev.1) u,
    ((s.correct X (ask u)).trans (rev.1 u).2).symm,switch_iff rev s.reader s.correct u⟩

def split (s : Supply) (C : Prog m) (X : Bits) (R S g : Bits → Bits)
    (gate : Three.Gate) (p : Bits) (A : List Bits) (r j z : Bits) :=
  exactOn S g gate X C ∧ ¬Transfer C (signal R gate p A r j z) ∧
  ∃ i l, rightBit i=rightBit l ∧
    let a := liveRow C.alpha i
    let b := liveRow C.alpha l
    let q := query R p A r j z false (rightBit i)
    (label C).target a=1 ∧ (label C).target b=0 ∧
    s.reader.answers q []=true ∧ signal R gate p A r j z false (rightBit i)=false ∧
    s.reader.answers X (ask a)=true ∧ s.reader.answers X (ask b)=false ∧
    reject S gate (pair X (ask a))=false ∧ reject S gate (pair X (ask b))=true ∧
    pick s.reader X (parent a)≠pick s.reader X (reserve a) ∧
    pick s.reader X (parent b)=pick s.reader X (reserve b) ∧
    ReaderGraph.atQ s.reader X (ask a) ≠ ReaderGraph.atQ s.reader X (ask b)

theorem on_page (s : Supply) (build : ∀ x, Thread.Built x (g x))
    (exactGate : Three.ExactGate g gate) (lifted : ReversePrefix.Reduction S)
    (last : event R g gate p A r j z M U)
    (rev : Return C X) (old : reversed C (signal R gate p A r j z)) :
    split s C X R S g gate p A r j z := by
  have check := evaluate build lifted (fun _ => (exactGate.2 _).1) rev
    (fun u => ⟨(ReversePrefix.gate_exact build lifted (fun _ => (exactGate.2 _).1)
      X (ask u) (exactGate.2 _).2).1,
      (ReversePrefix.gate_exact build lifted (fun _ => (exactGate.2 _).1)
      X (reserve u) (exactGate.2 _).2).1⟩)
  obtain ⟨i,l,same,clear,one,zero,left,right,actual⟩ := separate rev last.1 old
  let a := liveRow C.alpha i
  let b := liveRow C.alpha l
  let q := query R p A r j z false (rightBit i)
  have live : Stars.live (g q) (Endgame.root q) :=
    (last.2.2.2.1 _ _).mpr (Bool.false_and _)
  obtain ⟨w,ok⟩ := (SAT.ThreeSAT.mem_language_iff_witness q).mp
    ((Plain.zero_live (build q)).mp live)
  have no : (label C).target b≠1 := zero.trans_ne zero_ne_one
  exact ⟨check,incompatible last.1 old,i,l,same,one,zero,
    (s.correct q []).mpr ⟨w,ok,List.nil_prefix⟩,clear,(s.correct _ _).mpr left,
    Bool.eq_false_iff.mpr (mt (s.correct _ _).mp right),(check a).1.2.mpr one,
    Bool.eq_true_of_not_eq_false (mt (check b).1.2.mp no),
    (read_target rev s a).2.2.mp one,
    Classical.byContradiction (fun h => no ((read_target rev s b).2.2.mpr h)),
    (actual s.reader s.correct).2.2⟩

def endpoint (s : Supply) (R S g : Bits → Bits) (gate : Three.Gate)
    (p : Bits) (A : List Bits) (r j z : Bits) :=
  (∃ X, Return single X ∧ reversed single (signal R gate p A r j z) ∧
      contrast R S gate X p A r j z ∧ split s single X R S g gate p A r j z) ∧
  (∀ n, ∀ C : Prog n, TraceTarget.Calculated C → reversed C (signal R gate p A r j z) →
    ∃ X, Return C X ∧ split s C X R S g gate p A r j z)

theorem every_circuit (s : Supply) (build : ∀ x, Thread.Built x (g x))
    (exactGate : Three.ExactGate g gate) (lifted : ReversePrefix.Reduction S)
    (last : event R g gate p A r j z M U) :
    endpoint s R S g gate p A r j z := by
  have family (n) (D : Prog n) (trace : TraceTarget.Calculated D)
      (old : reversed D (signal R gate p A r j z)) :
      ∃ X, Return D X ∧ split s D X R S g gate p A r j z := by
    obtain ⟨X,rev⟩ := compiled trace
    exact ⟨X,rev,on_page s build exactGate lifted last rev old⟩
  have old := (ordinary last.1).2
  obtain ⟨X,rev,div⟩ := family _ single one_trace old
  have showPair : contrast R S gate X p A r j z := by
    unfold contrast
    intro a b
    obtain ⟨_,_,_,_,_,_,zero,one⟩ := pair_values
    obtain ⟨_,_,back⟩ := actual_pair rev
    exact ⟨zero,one,rfl,(last.1 _ _).trans (Bool.false_and _),
      (last.1 _ _).trans (Bool.false_and _),
      Bool.eq_true_of_not_eq_false (fun h => zero_ne_one (zero.symm.trans ((div.1 a).1.2.mp h))),
      (div.1 b).1.2.mpr one,back⟩
  exact ⟨⟨X,rev,old,showPair,div⟩,family⟩

set_option maxHeartbeats 1750000 in
theorem actual (s : Supply) :
    ∃ (R S g : Bits → Bits) (gate : Three.Gate) (k : ℕ) (M : TM k) (U : ℕ → ℕ)
      (mach : Cube.Machines) (pr : Process mach),
      R∈FP ∧ Parity.Reduction R ∧ S∈FP ∧ ReversePrefix.Reduction S ∧
      g∈FP ∧ (∀ x, Thread.Built x (g x)) ∧ Three.ExactGate g gate ∧
      ∀ L, ∃ (u l h : ℕ) (T : Finset Bits),
        let p := Shore.page mach.A l
        let t := h-2
        let A := (Trail.log pr.writer.fn pr.reader.fn p t).tests
        let fault := Trail.failure pr.writer.fn pr.reader.fn p
        L≤u ∧ 0<u ∧ Shore.real mach.A l ∧ Cube.Bundle.Output mach pr p h T ∧
        Parity.sequence R g gate M U p pr.writer.fn pr.reader.fn h ∧
        endpoint s R S g gate p A (fault t) (fault (t+1)) (fault 0) := by
  obtain ⟨S,fast,lifted⟩ := ReversePrefix.reduce
  obtain ⟨_,_,_,R,_,g,gate,k,_,M,U,mach,pr,fp,red,fg,built,cheap,_,_,stages⟩ :=
    Parity.actual s
  refine ⟨R,S,g,gate,k,M,U,mach,pr,fp,red,fast,lifted,fg,built,cheap,fun L => ?_⟩
  obtain ⟨u,l,_,h,_,_,T,_,_,_,lo,pos,_,real,_,out,assembled⟩ := stages L
  have seq := assembled.2.1
  have endTable := seq.2.2.2.2.2.2
  exact ⟨u,l,h,T,lo,pos,real,out,seq,every_circuit s built cheap lifted endTable⟩

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.read_target
#print axioms FinalWeave.Reverse.on_page
#print axioms FinalWeave.Reverse.every_circuit
#print axioms FinalWeave.Reverse.actual
