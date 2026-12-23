import ScopePrint

/-! Interpret all input words. An invalid encoding has no witnesses and goes to the same negative middle board. Equality of Boolean functions concerns the original labelled variables, not the number of unused padding bits. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

def valid (x : W) := ∃ F : CNF, x=F.encode ∧ F.Is3CNF
def source (x : W) : CNF := if h : valid x then Classical.choose h else impossible
theorem input (h : valid x) : x=(source x).encode ∧ (source x).Is3CNF := by
  rw [source,dite_eq_left h];exact Classical.choose_spec h
theorem decoded_input (h : φ.Is3CNF) : source φ.encode=φ :=
  (CNF.encode_injective (input (show valid φ.encode from ⟨φ,rfl,h⟩)).1).symm
theorem good (x : W) : (source x).Is3CNF := by
  by_cases h : valid x
  · exact (input h).2
  rw [source,dite_eq_right h];exact impossible_type
theorem rejected (h : ¬valid x) (a : TotalAssignment) : CNF.evalTotal a (source x)=false := by
  rw [source,dite_eq_right h,no_entry]
theorem sound {w : W} (g : ThreeSAT.Witness x w) : valid x := by
  obtain ⟨F,r,_⟩ := g.1
  exact ⟨F,r,(ThreeSAT.Syntax.encode_mem_language_iff _).mp (r ▸ g.2)⟩
theorem ticket (x w : W) :
    ThreeSAT.Witness x w ↔ w.length≤x.length+1 ∧ CNF.evalTotal (Assignment.get w) (source x)=true := by
  by_cases h : valid x
  · obtain ⟨φ,rfl,t⟩ := h
    rw [decoded_input t,CNF.evalTotal_get_internal];exact Inside.Channel.truth t _
  exact iff_of_false (fun t => h (sound t))
    (fun t => Bool.false_ne_true ((rejected h _).symm.trans t.2))

theorem bounded (x : W) : limit (x.length+1) (source x) := by
  by_cases h : valid x
  · obtain ⟨φ,rfl,t⟩ := h
    rw [decoded_input t];exact standard _
  exact fun a b _ => (rejected h a).trans (rejected h b).symm
theorem fits (x : W) : width (source x)≤x.length+1 :=
  Nat.find_min' _ ⟨Nat.succ_pos _,bounded x⟩
def save (x : W) (a : TotalAssignment) := Assignment.ofFn (x.length+1) a
theorem stored (x : W) (a : TotalAssignment) {i : ℕ} (k : i<x.length+1) :
    Assignment.get (save x a) i=a i := Assignment.ofFn_get a k
theorem passes (x : W) (a : TotalAssignment) :
    ThreeSAT.Witness x (save x a) ↔ CNF.evalTotal a (source x)=true := by
  rw [ticket,bounded x _ a (fun _ k => stored x a k)]
  exact and_iff_right (Assignment.ofFn_length _ _).le
theorem live_source (x : W) : live (source x) ↔ x∈ThreeSAT.language := by
  rw [ThreeSAT.mem_language_iff_witness]
  exact ⟨fun ⟨_,t⟩ => ⟨_,(passes _ _).mpr t⟩,
    fun ⟨w,t⟩ => ⟨_,((ticket _ w).mp t).2⟩⟩

def compress (x : W) := middle (source x)
theorem problem (x : W) : Elevator.Middle.asks (compress x) ↔ x∈ThreeSAT.language :=
  (verdict _ (good x)).trans (live_source x)
theorem restored (x : W) : same (back (compress x)) (source x) := returns (good x)
theorem coding (x y : W) : compress x=compress y ↔ same (source x) (source y) :=
  quotient (good _) (good _)
theorem replay (x : W) (d : Bool) :
    compress (reverse d (compress x)).encode=compress x := by
  rw [coding,decoded_input (type_reverse _ _)]
  exact fun w => (reverses _ _ _).trans (restored _ w)
theorem calibrated (g : compress∈FP) : P=NP := by
  have r : ThreeSAT.language ≤ₚ Elevator.Middle.language := ⟨_,g,fun x => (problem x).symm⟩
  exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P Elevator.Middle.in_P)

end
end KnotRoundTrip.Next.Scope
