import PickPacket
import GuardExchange

/-! Fixed-packet and cross-packet order of quantifiers for actual Q.
The lower bound holds even if the selector owes nothing outside a
single series of YES packets and one fixed code compiler. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

variable {R : Bits → Bits} {q : Polynomial ℕ}
def Hits (R : Bits → Bits) :=
  ∀ x, ¬honest x.length (candidate x) →
    pair (point x) (R (point x))∉body
def Series (R : Bits → Bits) :=
  ∀ n c, fit n c → ¬honest n c →
    Coast.Miss body width (page n) c (R (pair (page n) c))

theorem all_to_some (u : Coast.uniformRow dom body width R) : Series R :=
  fun n c _ h => (u _ (valid_packet (desc n)) c).mp h
theorem some_to_hits (u : Series R) : Hits R :=
  fun x e => (u _ _ (measured (ranges x x.length)).2.1 e).2

theorem missed (d : Coast.Contract dom body width q) (n : ℕ) (c : Bits)
    (h : honest n c) (r : Bits) : pair (pair (page n) c) r∈body := by
  by_cases t : r.length=width (page n)
  · exact h _ t
  exact d.off _ _ _ (valid_packet _) t

theorem load (d : Coast.Contract dom body width q) (x : Bits) :
    x∈SAT.language ↔ input x ∈ polyExistsLang q bodyᶜ := by
  let y := ThreeSAT.reduction x
  have a := Coast.packet d (page y.length) (candidate y)
  have b : page y.length∈dom := valid_packet _
  rw [and_iff_right b] at a
  rw [(match_sat x).2]
  change ¬Coast.Good _ _ (page y.length) (candidate y) ↔
    pair (page y.length) (candidate y)∈polyExistsLang q bodyᶜ
  rw [←a]
  simp [CoastlineQ.Pass,mem_polyExistsLang]

theorem complete (d : Coast.Contract dom body width q) :
    NPComplete (polyExistsLang q bodyᶜ) :=
  NPComplete.of_mem_of_reduction SAT.NPHard_language
    (BarrierRoundTrip.exists_bound _ (P_compl d.cheap)) ⟨input,uniform,load d⟩

theorem power (r : R∈FP) (u : Hits R) : P=NP := by
  obtain ⟨_,d⟩ := contract
  have v : SAT.language ≤ₚ bodyᶜ := by
    refine ⟨_,mem_FP_pair uniform (mem_FP_comp uniform r),fun x => ?_⟩
    let y := ThreeSAT.reduction x
    rw [(match_sat x).2]
    change ¬honest y.length (candidate y) ↔ pair (point y) (R (point y))∉body
    exact ⟨u y,fun t g => t (missed d _ _ g _)⟩
  exact SAT.NPHard_language.P_eq_NP_of_mem_P (v.mem_P (P_compl d.cheap))

theorem full : (∃ R∈FP, Coast.uniformRow dom body width R) ↔ P=NP := by
  exact ⟨fun ⟨_,r,u⟩ => power r (some_to_hits (all_to_some u)),fun e => (solutions e).2⟩
theorem only_series : (∃ R∈FP, Series R) ↔ P=NP := by
  refine ⟨fun ⟨_,r,u⟩ => power r (some_to_hits u),fun e => ?_⟩
  obtain ⟨R,r,h⟩ := (solutions e).2
  exact ⟨R,r,all_to_some h⟩
theorem only_codes : (∃ R∈FP, Hits R) ↔ P=NP := by
  refine ⟨fun ⟨_,r,u⟩ => power r u,fun e => ?_⟩
  obtain ⟨R,r,h⟩ := only_series.mpr e
  exact ⟨R,r,some_to_hits h⟩

/-- Every fixed packet can have a different, finite adversary. No
uniform time or description-length assertion across packets is made. -/
theorem fixed (n : ℕ) :
    ∃ F∈FP, ∀ c, fit n c → ¬honest n c →
      Coast.Miss body width (page n) c (F c) := by
  let p := page n
  let b := p.length^3
  let k := width p
  have e : ¬(∃ c : Bits, c.length≤b ∧ ¬honest n c ∧
      ∀ r : Bits, r.length=k → pair (pair p c) r∈body) := fun ⟨_,_,no,t⟩ => no t
  rw [CoastlineQ.Exchange.swap b k (fun c => ¬honest n c)
    (fun c r => pair (pair p c) r∈body)] at e
  push Not at e
  obtain ⟨F,r,t,h⟩ := e
  exact ⟨F,r,fun c a u => ⟨t _ a,h _ a u⟩⟩

end
end KnotRoundTrip.Next.Shore.Pick
