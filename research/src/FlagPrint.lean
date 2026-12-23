import FlagReach

/-! A single ordinary FP clause generator. It writes the graph,
the chain, and every unused pair as a tautology of the same width
as a genuine exclusion. No truth predicate on cliques is needed. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}

open TapeCuts (emit_clause emit_array)
variable {Z : W → W} {J K : W → ℕ}
theorem size_fp : UnaryFn (fun z => (graph z).size) :=
  (UnaryFn.length (mem_FP_comp Residue.public_fp pairFst_mem_FP)).add (UnaryFn.const 1)
theorem start_fp : UnaryFn startAt := (Spot.cost_index.add Spot.cost_width).add (UnaryFn.const 1)

theorem wire_fp (u : Z∈FP) (k : UnaryFn K) : UnaryFn (fun x => wire (graph (Z x)) (Z x) (K x)) :=
  UnaryFn.ite (FPPred.eq k (UnaryFn.const 0)) (UnaryFn.const 2)
    (((start_fp.comp u).add (size_fp.comp u)).add (k.sub (UnaryFn.const 1)))

def item (f : W → Lit) :=
  UnaryFn (fun x => (f x).var) ∧ FPPred (fun x => (f x).sign=true)

theorem item.neg {f : W → Lit} (a : item f) : item (fun x => (f x).neg) :=
  ⟨a.1,a.2.not.of_iff (fun x => by simp [Lit.neg])⟩
theorem item.plus (k : UnaryFn K) : item (fun x => Lit.pos (K x)) := ⟨k,FPPred.const (true=true)⟩
theorem item.minus (k : UnaryFn K) : item (fun x => Lit.negVar (K x)) := ⟨k,FPPred.const (false=true)⟩
theorem item.vertex (u : Z∈FP) (k : UnaryFn K) : item (fun x => lit (Z x) (K x)) :=
  ⟨(start_fp.comp u).add k,(FPPred.eq k (UnaryFn.const 0)).not.of_iff
    (fun x => by simp [lit])⟩

theorem triple {f g h : W → Lit} (a : item f) (b : item g) (c : item h) :
    (fun z => CNF.encode [[f z,g z,h z]])∈FP := by
  have q : (fun _ : W => Clause.encode [])∈FP := constFn_mem_FP _
  have k := Elevator.Middle.write_lit a.1 a.2 (Elevator.Middle.write_lit b.1 b.2
    (Elevator.Middle.write_lit c.1 c.2 q))
  have r : (fun _ : W => CNF.encode [])∈FP := constFn_mem_FP _
  exact emit_clause (c:=fun z => [f z,g z,h z]) k r

theorem exclude_fp (u : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    FPPred (fun x => (graph (Z x)).exclude (J x) (K x)=true) := by
  have b := mem_FP_comp (mem_FP_comp u Residue.public_fp) pairSnd_mem_FP
  have a := (j.mul (size_fp.comp u)).add k
  exact ((FPPred.eq j k).not.and (FPPred.getBit b a)).of_iff
    (fun t => by simp [graph,forbid,Assignment.get])

theorem check_fp (u : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    (fun x => CNF.encode [check (graph (Z x)) (Z x) (J x) (K x)])∈FP := by
  have a := (item.vertex u j).neg
  have b := item.vertex u k
  have p := (exclude_fp u j k).ite_mem_FP (triple a b.neg b.neg) (triple a b.neg b)
  refine mem_FP_of_eq p fun x => ?_
  rw [check];split <;> rfl

theorem rule_fp (u : Z∈FP) (k : UnaryFn K) :
    (fun x => CNF.encode [rule (graph (Z x)) (Z x) (K x)])∈FP :=
  triple (item.minus (wire_fp u k)) (item.vertex u k)
    (item.plus (wire_fp u (k.add (UnaryFn.const 1))))

theorem last_fp : (fun z => CNF.encode [terminal (graph z) z])∈FP := by
  have u := item.minus (wire_fp id_mem_FP size_fp)
  exact triple u u u

end
end KnotRoundTrip.Next.Flags
