import OwnCubeTwinsData

/-! On the cylinder of a fixed linear scan, the already proved
pointwise time bound rules out agreement with Q. The original
positive language still supplies actual raw bytes, whose successful
initial evaluation proves well-formedness at the required arity. -/
namespace CoastlineQ.Own.Cube.Twins
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

private theorem cheap {K n : ℕ} (big : (3*K+1)^2≤n) :
    K*(n+2)≤Size.width n := by
  have l : 3*K+1≤Nat.sqrt n := Nat.le_sqrt'.mpr big
  have pos : 0<n := lt_of_lt_of_le (by positivity) big
  calc
    K*(n+2) ≤ K*(3*n) := Nat.mul_le_mul_left _ (by omega)
    _ = n*(3*K) := by ring
    _ ≤ n*Nat.sqrt n := Nat.mul_le_mul_left _ (by omega)

theorem not_real : ∃ N, ∀ pad, N≤(Shore.page source pad).length → ¬Shore.real source pad := by
  obtain ⟨K,L,_,lower⟩ := Plain.lower source active
  refine ⟨max L ((3*K+1)^2),fun pad high real => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp high
  obtain ⟨f,r,h,_⟩ := run (Shore.page source pad)
  exact (cheap b).not_gt (lower ⟨pad,real⟩ a _ f r h)

theorem opposite : ∃ N, ∀ p : Bits, N≤p.length → p∈Cylinder.block source p.length →
    (p∈Shore.Q ↔ parity p=false) := by
  obtain ⟨K,L,_,bound⟩ := Plain.cylinder source active
  refine ⟨max L ((3*K+1)^2),fun p high inside => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp high
  obtain ⟨f,r,h,bit⟩ := run p
  have miss : ¬(p∈Shore.Q ↔ f.output.cells 1=Γ.one) :=
    fun correct => (cheap b).not_gt ((bound _ a).2 p inside _ f r h correct)
  rw [bit] at miss
  constructor
  · intro inQ
    apply Bool.eq_false_iff.mpr
    intro one
    rw [one] at miss
    exact miss (iff_of_true inQ rfl)
  intro zero
  rw [zero] at miss
  exact Classical.byContradiction (fun no => miss (iff_of_false no (by decide)))

/-- Every sufficiently long free word is a page and has the
negative of its parity as membership bit. No qualification is assumed. -/
theorem cylinder : ∃ N, ∀ y : Bits, N≤y.length →
    (Cylinder.code source y∈Shore.Q ↔ parity y=false) := by
  obtain ⟨N,ok⟩ := opposite
  refine ⟨N,fun y high => ?_⟩
  have large : N≤(Cylinder.code source y).length := by rw [Cylinder.size];omega
  have mem : Cylinder.code source y∈Cylinder.block source (Cylinder.code source y).length := by
    apply Finset.mem_image.mpr
    refine ⟨y,?_,rfl⟩
    rw [Cylinder.size,Nat.add_sub_cancel_left]
    exact (Coast.Native.words_iff _ _).mpr rfl
  have result := ok _ large mem
  rw [Cylinder.code,payload] at result
  exact result

structure Paid {j : ℕ} (A : TM j) (d : ℕ) (C : RawCircuit) : Prop where
  budget : Bare.original A d C
  eligible : Bare.Valid (Shore.page A d) C.encode
  all : ∀ r, Shore.rawTest (Shore.page A d) C.encode r=[true]

private def slots : Coast.Native.Addr := Tickets.two (.work 0) (.out 0)
private theorem distinct : Function.Injective slots := by
  intro i k e
  fin_cases i <;> fin_cases k <;> first | rfl | cases e

private theorem formed {P : Packet} {C : RawCircuit} {t : ℕ}
    {m : Coast.Native.Meta P.D.toTM.Q} {a : Coast.Native.Addr} {v : Coast.Native.Ink}
    (hit : inv P C t m a v=true) : C.WellFormed (Coast.Native.width P.w) := by
  let input := Coast.Native.query P.D P.w t m a v
  have size : input.length=Coast.Native.width P.w := Coast.Native.fixed _ _ _
  rw [←size,←RawCircuit.eval?_isSome_iff_internal]
  change (C.eval? input).getD false=true at hit
  cases eq : C.eval? input with
  | none => rw [eq] at hit;exact (Bool.false_ne_true hit).elim
  | some _ => rfl

theorem payable {j : ℕ} (A : TM j) (d : ℕ) (yes : Shore.page A d∈Shore.Q) :
    ∃ C, Paid A d C := by
  obtain ⟨valid,c,fee,check⟩ := (Shore.original _).mp yes
  obtain ⟨_,contract⟩ := Shore.contract
  have rows (r : Bits) : Shore.rawTest (Shore.page A d) c r=[true] := by
    apply ((Shore.applies _ _ _).mp _).2
    by_cases e : r.length=Shore.width (Shore.page A d)
    · exact check _ e
    exact contract.off _ _ _ valid e
  obtain ⟨C,rfl⟩ := Select.extract A d c (fun r _ _ => rows r)
  refine ⟨C,⟨?_,fee⟩,⟨valid,fee,check⟩,rows⟩
  have small (i : Fin 2) : Coast.Native.addressAtMost (2^(Select.packet A d).w-1) (slots i) := by
    fin_cases i <;> exact Nat.zero_le _
  exact formed (P:=Select.packet A d) (Select.terminal A d (C:=C)
    (fun r _ _ => rows r) (t:=0) .zero (Nat.zero_le _) slots distinct small)

end
end CoastlineQ.Own.Cube.Twins
#print axioms CoastlineQ.Own.Cube.Twins.not_real
#print axioms CoastlineQ.Own.Cube.Twins.cylinder
#print axioms CoastlineQ.Own.Cube.Twins.payable
