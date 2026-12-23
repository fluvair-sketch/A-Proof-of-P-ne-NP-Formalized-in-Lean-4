import LiftConcrete
import LiftRetry

namespace Elevator.Concrete
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (tile pack)
open scoped Classical
noncomputable section

theorem extract {n : ℕ} {w : World} {b : Spec} {t : W}
    (ok : ThreeSAT.Witness (form n).encode (front w b ++ t)) :
    Assignment.get t 0=b (serial w) ∧ ∃ i : Fin 6, Assignment.get t (1+i.val)=true := by
  obtain ⟨⟨g,e,_,a⟩,_⟩ := ok
  have eq : form n=g := CNF.encode_injective e
  subst g
  obtain ⟨i,h⟩ := onto w
  have pair := (semantic n w b t).mp a i
  exact ⟨(pair.2 (pair.1 h.symm)).trans (by rw [h]),i,pair.1 h.symm⟩

def flags (w : World) := List.ofFn (fun i : Fin 6 => decide (w=code i))
theorem accept (n : ℕ) (w : World) (b : Spec) :
    ThreeSAT.Witness (form n).encode (front w b ++ b (serial w) :: flags w) := by
  refine ⟨⟨form n,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr (three n)⟩
  · have := (sizes n).2
    have len : (flags w).length=6 := List.length_ofFn
    rw [List.length_append,width,List.length_cons,len]
    omega
  · apply (semantic _ _ _ _).mpr
    intro i
    have h : Assignment.get (b (serial w) :: flags w) (1+i.val)=decide (w=code i) := by
      rw [Assignment.get,Nat.add_comm,List.getElem?_cons_succ,
        List.getElem?_eq_getElem (by rw [flags,List.length_ofFn];exact i.isLt)]
      simp only [flags,List.getElem_ofFn];rfl
    rw [h,decide_eq_true_eq]
    exact ⟨id,fun e => by rw [← e];rfl⟩

theorem forced (n : ℕ) (w : World) (b : Spec) : Forced (Q n w b) (b (serial w)) := by
  constructor
  · intro h
    change ThreeSAT.Witness (form n).encode (front w b) at h
    rw [← List.append_nil (front w b)] at h
    obtain ⟨i,p⟩ := (extract h).2
    simp [Assignment.get] at p
  · intro d
    constructor
    · rintro ⟨v,a,t,ht⟩
      change (front w b ++ [d]) ++ t = v at ht
      rw [← ht,List.append_assoc] at a
      exact (extract a).1
    · intro e
      subst d
      exact ⟨_,accept n w b,flags w,List.append_assoc _ _ _⟩

theorem scene (n : ℕ) : Scene 2 (Q n) := by
  refine ⟨forced n,fun w v b c => ?_,fun w v b => ?_⟩
  · have h : (raw w b).length=(raw v c).length := by simp [raw,values,marker,Door]
    exact EqualCode.board h (form n).encode []
  · exact exact_two _ _ _ (by rw [width,width]) (n+13) (radius n w b)

def base (n : ℕ) (w : World) (b : Spec) : W :=
  delimit (form n).encode ++ (pack (values b ++ marker w) ++ [false,w.2])

theorem ending (n : ℕ) (w : World) (b : Spec) :
    packed (Q n w b) = base n w b ++ [!w.2,false] := by
  simp only [Q,packed,pair,front,raw,base,pack,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.append_assoc]
  cases e : w.2 <;> rfl

theorem phaseReader : ∃ f : List ℕ → Bool, ∀ (n : ℕ) (w : World) (b : Spec),
    f (view 3 (Q n w b))=w.2 := by
  obtain ⟨pick,read⟩ := ReadEnd.read_component
  refine ⟨fun s => decide (pick s=1),fun n w b => ?_⟩
  change decide (pick (PNP.TriangleSimulation.signature 3 (packed (Q n w b)))=1) = _
  rw [ending,read]
  cases w.2 <;> rfl

theorem sharp (n k : ℕ) : Scene k (Q n) ↔ k≤2 := by
  constructor
  · intro r
    by_contra! high
    obtain ⟨f,read⟩ := phaseReader
    have eq : view 3 (Q n (0,false) orientation) = view 3 (Q n (0,true) orientation) :=
      LivePairs.lower (by omega : 3≤k) (congrArg Prod.fst (r.agreement _ _ _))
    have p := congrArg f eq
    rw [read,read] at p
    contradiction
  · intro le
    have a := scene n
    refine ⟨a.truth,a.geometry,fun u v b => ?_⟩
    have e := a.agreement u v b
    exact Prod.ext (LivePairs.lower le (congrArg Prod.fst e))
      (funext fun d => LivePairs.lower le (congrFun (congrArg Prod.snd e) d))

end
end Elevator.Concrete
#print axioms Elevator.Concrete.forced
#print axioms Elevator.Concrete.scene
#print axioms Elevator.Concrete.phaseReader
#print axioms Elevator.Concrete.sharp
