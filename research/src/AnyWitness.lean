import AnyRead

/-! Evaluate both literal print orders from the public word alone. All answers agree with the original 3-CNF on every input. Being in the image of physical compression is equivalent to the source being positive on this family. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope.Arity (word permits)
open Scope (back reverse)
def start (x : W) := middle (Tandem.middle x)
def input (x : W) := text (Tandem.middle x)
def new (d : Bool) (z : W) := (reverse d z).encode
theorem entry_fp : start∈FP := mem_FP_comp Tandem.start_fp middle_fp
theorem input_fp : input∈FP := mem_FP_comp Tandem.start_fp text_fp
theorem new_fp (d : Bool) : new d∈FP := Scope.both_fp d
theorem offered (x : W) : Elevator.Middle.asks (start x) := asked _
theorem solution (x : W) : input x∈ThreeSAT.language ↔ x∈SAT.language :=
  (yes _).trans (Tandem.original _)
theorem matching (d : Bool) (z : W) :
    Scope.same (reverse d (middle z)) (board z) :=
  fun a => (Scope.reverses d (middle z) a).trans (exact_back z a)
theorem recovered (z w : W) : permits (middle z) w ↔ ThreeSAT.Witness (text z) w := by
  rw [permits,read_width,Inside.Channel.truth (Scope.type_back _) _,
    and_iff_right (List.length_take_le _ _),←CNF.evalTotal_get_internal,
    Scope.Arity.cutting,exact_back z,Scope.ticket,Scope.Arity.arity,decoded]
theorem true_here (x : W) :
    (∃ w, permits (start x) w) ↔ x∈SAT.language := by
  rw [←solution,ThreeSAT.mem_language_iff_witness]
  exact exists_congr (recovered (Tandem.middle x))

theorem authentic_yes (v : x∈SAT.language) : start x=word (input x) :=
  genuine ((Tandem.original x).mpr v)
theorem certified (x : W) : (∃ a, start x=word a) ↔ x∈SAT.language := by
  refine ⟨fun ⟨a,e⟩ => ?_,fun h => ⟨_,authentic_yes h⟩⟩
  have p := offered x
  rw [e,Scope.Arity.meaning] at p
  obtain ⟨w,v⟩ := (ThreeSAT.mem_language_iff_witness a).mp p
  apply (true_here _).mp
  exact ⟨w,by rw [e];exact (Scope.Arity.tests _ _).mpr v⟩

theorem original_evidence (d : Bool) (z : W) :
    new d (middle z)∈ThreeSAT.language ↔ Tandem.test z := by
  rw [new,ThreeSAT.encode_mem_language_iff,and_iff_right (Scope.type_reverse _ _),
    CNF.satisfiable_iff_functionSatisfiable_internal,←yes,text,ThreeSAT.encode_mem_language_iff,
    and_iff_right (show (board z).Is3CNF from typed z _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact exists_congr (fun a => by rw [matching d z a])
theorem decision (d : Bool) (x : W) : new d (start x)∈ThreeSAT.language ↔ x∈SAT.language :=
  (original_evidence d _).trans (Tandem.original x)

def language (d : Bool) : Language := {z | Elevator.Middle.asks z ∧ new d z∈ThreeSAT.language}
theorem hard (d : Bool) : SAT.language ≤ₚ language d :=
  ⟨_,entry_fp,fun x => ((and_iff_right (offered x)).trans (decision d x)).symm⟩
theorem np (d : Bool) : language d∈NP := by
  have f : FPPred Elevator.Middle.asks := Elevator.Middle.test_fp
  have u : language d ≤ₚ ThreeSAT.language := by
    refine ⟨_,f.ite_mem_FP (new_fp d) (constFn_mem_FP Scope.impossible.encode),fun z => ?_⟩
    change _ ∧ _ ↔ (if Elevator.Middle.asks z then new d z else _)∈ThreeSAT.language
    by_cases h : Elevator.Middle.asks z
    · rw [ite_eq_left h,and_iff_right h]
    rw [ite_eq_right h]
    apply iff_of_false (fun p => h p.1)
    rw [ThreeSAT.encode_mem_language_iff,CNF.satisfiable_iff_functionSatisfiable_internal]
    rintro ⟨_,a,k⟩
    exact Bool.false_ne_true ((Scope.no_entry a).symm.trans k)
  exact u.mem_NP ThreeSAT.language_mem_NP
theorem completeness (d : Bool) : NPComplete (language d) :=
  NPComplete.of_mem_of_reduction SAT.NPHard_language (np d) (hard d)

end
end KnotRoundTrip.Next.AnyTicket
