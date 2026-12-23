import FeasibleMany
import ERack

/-! Compile a fixed assignment prefix into ordinary exact-3 clauses.
The variable indices and the length of the addition depend only on
the prefix LENGTH. Thus this operation respects the genuinely equal-
size fork, unlike a generic reduction that may change lengths. -/
namespace KnotRoundTrip.Next.Feasible.Pins
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

def atIndex (w : W) (i : ℕ) :=
  let b := Assignment.get w i
  Elevator.Middle.clause i b b b
def extra (w : W) : CNF := (List.range w.length).map (atIndex w)
def build (z : W) := pairFst z ++ (extra (pairSnd z)).encode

theorem fast : (fun v => (extra v).encode)∈FP := by
  have lit : FPPred (fun t => Assignment.get (pairFst t) (pairSnd t).length=true) :=
    FPPred.getBit pairFst_mem_FP UnaryFn.index
  have one : (fun v => CNF.encode [atIndex (pairFst v) (pairSnd v).length])∈FP :=
    Elevator.Middle.write_clause UnaryFn.index lit lit lit (constFn_mem_FP [])
  refine mem_FP_of_eq (flatMap_range_mem_FP one id_mem_FP) ?_
  intro w
  simp only [id_eq,pairFst_pair,pairSnd_pair,List.length_replicate,extra]
  generalize List.range w.length=l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,ih];exact (CNF.encode_append [_] _).symm

theorem build_fp : build∈FP := by
  have u := Cobham.appendFn_mem_FP pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP fast)
  exact u

theorem size {v w : W} (p : v.length=w.length) :
    (extra v).encode.length=(extra w).encode.length := by
  rw [extra,extra,p];generalize List.range w.length=l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append,ih,atIndex,Elevator.Middle.clause,Clause.length_encode,
      List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]

theorem legal (v : W) : (extra v).Is3CNF := by
  intro c m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m;rfl

theorem eval (v : W) (a : TotalAssignment) :
    CNF.evalTotal a (extra v)=true ↔ ∀ i<v.length, a i=Assignment.get v i := by
  simp only [extra,CNF.evalTotal,List.all_map,List.all_eq_true,List.mem_range,
    Function.comp_apply,atIndex,Elevator.Middle.clause,Clause.evalTotal,Lit.evalTotal,
    List.any_cons,List.any_nil,Bool.or_self,Bool.or_false,beq_iff_eq]

theorem has_prefix {w : W} (a : TotalAssignment) {n : ℕ} (l : w.length≤n)
    (h : ∀ i<w.length, a i=Assignment.get w i) : w <+: Assignment.ofFn n a := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by rw [List.length_take,Assignment.ofFn_length,min_eq_left l])
  intro i p _
  have e := (Assignment.ofFn_get a (p.trans_le l)).trans (h i p)
  have t : i<(Assignment.ofFn n a).length := by rw [Assignment.ofFn_length];exact p.trans_le l
  rw [Assignment.get,List.getElem?_eq_getElem t,Assignment.get,List.getElem?_eq_getElem p] at e
  rw [List.getElem_take];exact e.symm

theorem live {x w : W} {φ : CNF} (e : x=φ.encode) (p : φ.Is3CNF) (l : w.length≤x.length+1) :
    build (pair x w)∈SAT.language ↔ Live x w := by
  have r : build (pair x w)=CNF.encode (φ++extra w) := by
    rw [build,pairFst_pair,pairSnd_pair,e,CNF.encode_append]
  constructor
  · rintro ⟨ψ,m,a,t⟩
    have c := CNF.encode_injective (r.symm.trans m);subst ψ
    rw [←CNF.evalTotal_get_internal,Pinned.eval_append,Bool.and_eq_true,eval] at t
    let f := Assignment.get a
    let u := Assignment.ofFn (x.length+1) f
    have h : CNF.eval u φ=true := by
      rw [←CNF.evalTotal_get_internal]
      refine Eq.trans ?_ t.1
      apply CNF.evalTotal_eq_of_agree_internal
      intro v hv b hb
      apply Assignment.ofFn_get
      rw [e]
      exact Nat.lt_succ_of_le (((Clause.var_le_maxVar hb).trans
        (CNF.clause_maxVar_le_maxVar hv)).trans (CNF.maxVar_le_encode_length _))
    have q : x∈ThreeSAT.Syntax.language := by rw [e,ThreeSAT.Syntax.encode_mem_language_iff];exact p
    exact ⟨u,⟨⟨_,e,(Assignment.ofFn_length _ _).le,h⟩,q⟩,has_prefix f l t.2⟩
  rintro ⟨a,⟨⟨ψ,m,_,t⟩,_⟩,v⟩
  have c := CNF.encode_injective (e.symm.trans m);subst ψ
  refine ⟨_,r,a,?_⟩
  rw [←CNF.evalTotal_get_internal,Pinned.eval_append,Bool.and_eq_true,eval]
  refine ⟨t,?_⟩
  obtain ⟨b,rfl⟩ := v
  exact fun i h => Assignment.get_append_left w b i h

end
end KnotRoundTrip.Next.Feasible.Pins
