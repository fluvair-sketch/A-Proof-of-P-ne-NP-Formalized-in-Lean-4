import OwnGrid

/-! Reuse the split clock and both absolute address banks. A native
reading already has width w, so its w-bit projections are exact, even
when the watch radius itself is larger than a representable address. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant.Early (Span Calendar)
open Bus (Calc)
open scoped Classical
noncomputable section

variable {D : TMDesc} {w b p R : ℕ} {C : RawCircuit}

theorem store_address (g : Shared D w b p R C) {a : Writable} (mem : a ∈ Motion.watch R)
    (i : Fin 2) : Calc (Bus.panel D w) C 2 (Motion.address w R a i) := by
  have inside := (Motion.member a).mp mem
  apply (Bus.location i g.common.top (g.addr i) a inside).adjust le_rfl
  intro x
  have fits : index (x.a i) < 2^w := (Bus.number (D:=D) i g.common.top).fit x
  rw [Motion.address,Motion.short,Nat.mod_eq_of_lt fits]
  constructor
  · intro eq
    rw [eq]
    exact ⟨inside,rfl,rfl⟩
  rintro ⟨_,tag,number⟩
  generalize x.a i=y at tag number ⊢
  cases y <;> cases a <;> simp [Bus.isOut,index] at tag number ⊢ <;> exact number

theorem store_row (g : Shared D w b p R C) (e : Span)
    (ordered : e.lo≤e.hi) (last : e.hi<2^(b+b)) (mem : e.cell ∈ Motion.watch R) :
    Calc (Bus.panel D w) C 16 (Motion.row w R e) := by
  have active : Calc (Bus.panel D w) C 6 (Motion.inside w e.lo e.hi) := by
    apply (range g ordered last).adjust le_rfl
    intro x
    rw [Motion.inside,Motion.shortTime,Nat.mod_eq_of_lt x.bound.1]
  have each (i : Fin 2) :=
    (store_address g mem i).imp (Bus.letter (D:=D) i g.common.top e.letter)
  apply (active.imp ((each 0).and (each 1))).adjust le_rfl
  intro x
  constructor
  · intro h live i
    fin_cases i
    · exact (h live).1
    · exact (h live).2
  · exact fun h live => ⟨h live 0,h live 1⟩

theorem store_small (g : Shared D w b p R C) {T : ℕ} (time : T<2^(b+b))
    {data : ℕ → Writable → Γ} {S : List Span} (cal : Calendar T (Motion.watch R) data S) :
    Calc (Bus.panel D w) C (17*S.length+1) (fun x => ∀ e∈S, Motion.row w R e x) := by
  apply Bus.all (P:=Motion.row w R) (n:=16) S
  intro e he
  obtain ⟨ordered,limit,mem,_⟩ := cal.sound e he
  exact store_row g e ordered (limit.trans_lt time) mem

theorem store (g : Shared D w b p R C) {T : ℕ} (time : T<2^(b+b))
    {data : ℕ → Writable → Γ} {S : List Span} (cal : Calendar T (Motion.watch R) data S) :
    Calc (Bus.panel D w) C (24*S.length+1) (fun x => ∀ e∈S, Motion.row w R e x) :=
  (store_small g time cal).raise (by omega)

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.store_address
#print axioms CoastlineQ.Own.Plain.store_row
#print axioms CoastlineQ.Own.Plain.store_small
#print axioms CoastlineQ.Own.Plain.store
