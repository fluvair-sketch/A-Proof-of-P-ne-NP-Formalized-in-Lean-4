import SingleDistanceBits

/-! Repeat tautological triples for *each* candidate assignment
coordinate. They cost real unary bits, so the input-length
conversion is recorded separately. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Repeat
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R V : Bits → Bits} {T W B : Bits → ℕ}

def copy (j : ℕ) : Clause := [.pos j,.negVar j,.negVar j]
def stream (n r : ℕ) : CNF := (List.range n).flatMap fun j => List.replicate r (copy j)
def raw (x : Bits) := Elevator.Screen.base x
def span (x : Bits) := (raw x).encode.length+1
def pad (r : ℕ) (x : Bits) := stream (span x) r ++ raw x
def packet (r : ℕ) (x : Bits) := Tandem.middle (pad r x).encode

theorem raw_code (x : Bits) : (raw x).encode=ThreeSAT.reduction x :=
  (Elevator.Screen.encode _).symm
theorem simple (x : Bits) : (raw x).Is3CNF := (Lift.canonical x).choose_spec.2
theorem realistic (r : ℕ) (x : Bits) : (pad r x).Is3CNF := by
  intro c p
  rcases List.mem_append.mp p with t|t
  · obtain ⟨j,_,h⟩ := List.mem_flatMap.mp t
    rw [(List.mem_replicate.mp h).2];rfl
  exact simple _ _ t
theorem fixed (h : φ.Is3CNF) (n : ℕ) : (CNF.to3Aux n φ).1=φ := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp l
    rw [CNF.to3Aux,ih v]
    simp [Clause.to3CNF]
theorem available (n : ℕ) (a : TotalAssignment) (r : ℕ) :
    CNF.evalTotal a (stream n r)=true := by
  rw [CNF.evalTotal,List.all_eq_true]
  intro c t
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp t
  rw [(List.mem_replicate.mp h).2]
  simp only [copy,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,List.any_cons,List.any_nil]
  cases a j <;> rfl

theorem meaning (r : ℕ) (x : Bits) :
    Overall.clean (packet r x) ∧ Overall.N (packet r x)=(pad r x).encode.length ∧
    (packet r x).length=12+3*(pad r x).encode.length ∧
    Overall.Expand.challenge (packet r x)=pad r x ∧ (Tandem.test (packet r x) ↔ x∈SAT.language) := by
  have h := Overall.yes (pad r x).encode
  refine ⟨(Overall.viable _).mpr h,?_,?_,?_,?_⟩
  · rw [packet,Tandem.middle,Overall.hit,Overall.fixed_length]
  · rw [packet,Tandem.middle,Overall.word_size,Overall.exact_size]
  · rw [Overall.Expand.challenge,packet,Tandem.middle,Overall.hit,Overall.fixed,(Overall.actual _ _).1]
    apply CNF.encode_injective
    rw [←Elevator.Screen.encode,ThreeSAT.reduction,CNF.decode?_encode]
    simp only [fixed (realistic r x)]
  rw [packet,Tandem.middle,Tandem.original]
  change (pad r x).encode∈CNFSAT.language ↔ _
  rw [CNFSAT.encode_mem_language_iff,←Elevator.Screen.holds x,
    CNF.satisfiable_iff_functionSatisfiable_internal,CNF.satisfiable_iff_functionSatisfiable_internal]
  exact exists_congr fun a => (Tandem.cat _ _ _).trans (and_iff_right (available _ _ _))

theorem raw_fp : (fun x => (raw x).encode)∈FP :=
  mem_FP_of_eq ThreeSAT.reduction_mem_FP (fun _ => (raw_code _).symm)
theorem span_fp : UnaryFn span := (UnaryFn.length raw_fp).add (UnaryFn.const 1)

theorem repeated (u : UnaryFn T) (p : UnaryFn W) :
    (fun x => (CNF.encode (List.replicate (T x) (copy (W x)))))∈FP := by
  have a := Tandem.column true false false p.lift p.lift p.lift
  have v := TapeCuts.emit_array u (fun x _ => [copy (W x)]) (TapeCuts.emit_clause a Tandem.nilF)
  refine mem_FP_of_eq v fun x => ?_
  have e (l : List ℕ) : l.flatMap (fun _ => [copy (W x)])=List.replicate l.length (copy (W x)) := by
    induction l with
    | nil => rfl
    | cons i l h => rw [List.flatMap_cons,h,List.length_cons,List.replicate_succ];rfl
  rw [e,List.length_range]
theorem pad_fp (v : UnaryFn T) : (fun x => (pad (T x) x).encode)∈FP := by
  have t := TapeCuts.emit_array span_fp (fun x j => List.replicate (T x) (copy j))
    (repeated v.lift UnaryFn.index)
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP t raw_fp) fun x => (CNF.encode_append _ _).symm
theorem packet_fp (v : UnaryFn T) : (fun x => packet (T x) x)∈FP :=
  mem_FP_comp (pad_fp v) Tandem.start_fp

end
end KnotRoundTrip.Next.Shore.Apex.Single.Repeat
