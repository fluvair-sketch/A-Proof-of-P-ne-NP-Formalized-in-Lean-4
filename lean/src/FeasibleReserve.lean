import FeasibleAdvice

/-! The whole prefix search on one source can be carried out at a
single exact length. Reserve a clause for every possible prefix
position, and make the unused ones tautologies. The public output
is the actual middle instance in our deformation problem. -/
namespace KnotRoundTrip.Next.Feasible.Reserve
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.PrefixLanguage (Live)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def slot (p : W) (j : ℕ) :=
  let b := Assignment.get p j
  Elevator.Middle.clause j b b (if j<p.length then b else !b)
def extra (x p : W) : CNF := (List.range (x.length+1)).map (slot p)
def fix (z : W) := pairFst z ++ (extra (pairFst z) (pairSnd z)).encode
def output (x p : W) := NameSwap.panel (fix (pair x p))
def width (x : W) := (output x []).length
def node (x p : W) := output x (p++[true])

theorem unit_fp : (fun z => CNF.encode
    [slot (pairSnd (pairFst z)) (pairSnd z).length])∈FP := by
  have p := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have b : FPPred (fun z => Assignment.get (pairSnd (pairFst z)) (pairSnd z).length=true) :=
    FPPred.getBit p UnaryFn.index
  have t := FPPred.lt UnaryFn.index (UnaryFn.length p)
  have flag : FPPred (fun z =>
      (if (pairSnd z).length<(pairSnd (pairFst z)).length then
        Assignment.get (pairSnd (pairFst z)) (pairSnd z).length else
        !Assignment.get (pairSnd (pairFst z)) (pairSnd z).length)=true) := by
    refine ((t.and b).or (t.not.and b.not)).of_iff fun z => ?_
    by_cases h : (pairSnd z).length<(pairSnd (pairFst z)).length <;>
      simp [h,Function.comp_apply]
  exact Elevator.Middle.write_clause UnaryFn.index b b flag (constFn_mem_FP [])

theorem fast : fix∈FP := by
  have n := (UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)
  have e : (fun z => (extra (pairFst z) (pairSnd z)).encode)∈FP := by
    refine mem_FP_of_eq (flatMap_range_mem_FP unit_fp n.mem_FP) ?_
    intro z
    simp only [pairFst_pair,pairSnd_pair,List.length_replicate,extra]
    generalize List.range ((pairFst z).length+1)=u
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.map_cons,List.flatMap_cons,ih];exact (CNF.encode_append [_] _).symm
  exact Cobham.appendFn_mem_FP pairFst_mem_FP e

theorem node_fp {x p : W → W} (f : x∈FP) (t : p∈FP) :
    (fun z => node (x z) (p z))∈FP := by
  have q := mem_FP_pair f (Cobham.appendFn_mem_FP t (constFn_mem_FP [true]))
  have v := mem_FP_comp (mem_FP_comp q fast) NameSwap.panel_fp
  exact v

theorem width_fp : UnaryFn width := by
  have a := mem_FP_comp (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fast
  have e := UnaryFn.length (mem_FP_comp a NameSwap.panel_fp)
  exact e

theorem size (x p v : W) : (extra x p).encode.length=(extra x v).encode.length := by
  unfold extra;generalize List.range (x.length+1)=u
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.map_cons,List.map_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append,ih,slot,Elevator.Middle.clause,Clause.length_encode,
      List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]

theorem length (x p : W) : (output x p).length=width x := by
  unfold width
  simp only [output,NameSwap.panel,NameSwap.jobsFor,Elevator.Middle.board,Elevator.Middle.jobs,
    fix,pair_length,pairFst_pair,pairSnd_pair,List.length_replicate,List.length_append,size x p []]

theorem legal (x p : W) : JointObservation.supported (output x p) :=
  JointObservation.honest _

theorem exactly {x p : W} (l : p.length≤x.length+1) (a : TotalAssignment) :
    CNF.evalTotal a (extra x p)=true ↔ ∀ i<p.length, a i=Assignment.get p i := by
  have each (j) : Clause.evalTotal a (slot p j)=true ↔ (j<p.length → a j=Assignment.get p j) := by
    by_cases v : j<p.length <;> cases h : Assignment.get p j <;> cases q : a j <;>
      simp [slot,Elevator.Middle.clause,Clause.evalTotal,Lit.evalTotal,v,h,q]
  simp only [extra,CNF.evalTotal,List.all_map,List.all_eq_true,List.mem_range,Function.comp_apply,each]
  exact ⟨fun h i t => h i (t.trans_le l) t,fun h i _ => h i⟩

theorem rigid {x p : W} {φ : CNF} (e : x=φ.encode) (h : φ.Is3CNF) (l : p.length≤x.length+1) :
    output x p∈obstruction ↔ Live x p := by
  have r : fix (pair x p)=CNF.encode (φ++extra x p) := by
    rw [fix,pairFst_pair,pairSnd_pair,CNF.encode_append,e]
  rw [output,Spot.Ordered.complete_problem.1]
  refine (Spot.active _ _).trans ?_
  change fix (pair x p)∈SAT.language ↔ _
  rw [←Pins.live e h l]
  have t : Pins.build (pair x p)=CNF.encode (φ++Pins.extra p) := by
    rw [Pins.build,pairFst_pair,pairSnd_pair,CNF.encode_append,e]
  have sat (ψ : CNF) : ψ.encode∈SAT.language ↔ ψ.FunctionSatisfiable := by
    rw [←CNF.satisfiable_iff_functionSatisfiable_internal]
    refine ⟨?_,fun v => ⟨_,rfl,v⟩⟩
    rintro ⟨ρ,u,m⟩
    exact (CNF.encode_injective u).symm ▸ m
  rw [r,t,sat,sat]
  unfold CNF.FunctionSatisfiable
  refine exists_congr fun a => ?_
  rw [Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    exactly l,Pins.eval]

end
end KnotRoundTrip.Next.Feasible.Reserve
