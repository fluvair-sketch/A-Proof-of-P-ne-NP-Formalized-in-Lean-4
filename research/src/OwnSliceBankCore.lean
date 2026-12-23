import OwnSliceMaskData
import OwnSlots
import OwnSplit
import OwnMeet

/-! Shared wires for all clock thresholds. The high comparisons
already include the original acceptance wire. Each low comparison
excludes the ordered head pair exactly at its own low endpoint. -/
namespace CoastlineQ.Own.Slice.Bank
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open Bus (Inputs Has Calc Field Digit Reading)
open scoped Classical
noncomputable section

variable {X : Type} {S : Inputs X} {C D : RawCircuit} {w : ℕ} {f g : X → ℕ}

private theorem original (S : Inputs X) (wf : C.WellFormed S.w) :
    Has S C (fun x => Binary.observe C (S.bits x) = true) := by
  have pos := S.live
  refine ⟨S.w+C.length-1,by omega,?_⟩
  intro x
  have top : C.TopologicallyWellFormed (S.bits x).length := by rw [S.size]; exact wf.2
  have stored := NativeJoin.from_pool (x := S.bits x) top
    (i := S.w+C.length-1) (by rw [S.size]; omega)
  have correct : Binary.observe C (S.bits x) = NativeJoin.pin C (S.w+C.length-1) (S.bits x) := by
    simp [Binary.observe,RawCircuit.eval?,wf.1,NativeJoin.pin,S.size]
  have bit : ∀ (b : Bool) {d : Decidable (b=true)}, @decide (b=true) d = b :=
    fun _ {_} => Bool.eq_iff_iff.mpr decide_eq_true_iff
  rw [bit,correct]
  exact stored

private theorem same_number (a : Field S C w f) (c : Field S C w g) :
    Calc S C (4*w+1) (fun x => f x = g x) := by
  have check (i) (hi : i < w) : Calc S C 3 (fun x => Digit f i x ↔ Digit g i x) := by
    have l := (a.reads i hi).calc
    have r := (c.reads i hi).calc
    apply ((l.imp r).and (r.imp l)).adjust le_rfl
    exact fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
  apply (Bus.all (P := fun i x => Digit f i x ↔ Digit g i x)
    (List.range w) (fun i h => check i (List.mem_range.mp h))).adjust (by rw [List.length_range])
  intro x
  constructor
  · intro all
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,decide_eq_decide]
    by_cases before : i < w
    · exact all i (List.mem_range.mpr before)
    have cap := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_of_not_gt before)
    rw [Nat.div_eq_of_lt ((a.fit x).trans_le cap),Nat.div_eq_of_lt ((c.fit x).trans_le cap)]
  intro eq i _
  simp only [Digit,eq]

variable (P : Packet) (b : ℕ)

private theorem compare_heads (top : C.TopologicallyWellFormed (width P.w)) :
    Calc (Bus.panel P.D P.w) C (8*P.w+6) (fun x => x.a = heads x.m) := by
  have left : Calc (Bus.panel P.D P.w) C (4*P.w+3) (fun x => x.a 0 = .work x.m.workHead) := by
    have tag := (Bus.side (D := P.D) (w := P.w) 0 top).calc.neg
    have eq := same_number (Bus.number (D := P.D) (w := P.w) 0 top) (Bus.work top)
    apply (tag.and eq).adjust (by omega)
    intro x
    simp only [Bus.addrNo,Bus.workNo]
    cases x.a 0 <;> simp [Bus.isOut,index]
  have right : Calc (Bus.panel P.D P.w) C (4*P.w+2) (fun x => x.a 1 = .out x.m.outHead) := by
    have tag := (Bus.side (D := P.D) (w := P.w) 1 top).calc
    have eq := same_number (Bus.number (D := P.D) (w := P.w) 1 top) (Bus.out top)
    apply (tag.and eq).adjust (by omega)
    intro x
    simp only [Bus.addrNo,Bus.outNo]
    cases x.a 1 <;> simp [Bus.isOut,index]
  apply (left.and right).adjust (by omega)
  intro x
  constructor
  · rintro ⟨l,r⟩
    funext i
    fin_cases i
    · exact l
    exact r
  intro eq
  rw [eq]
  exact ⟨rfl,rfl⟩

def upper (C : RawCircuit) (j : ℕ) (x : Reading P.D P.w) :=
  inv P C x.t x.m x.a x.v = true ∧ x.t / 2^b ≤ j

def lower (u : ℕ) (x : Reading P.D P.w) :=
  x.t % 2^b ≤ u ∧ ¬ (x.t % 2^b = u ∧ x.a = heads x.m)

structure Ready (C D : RawCircuit) : Prop where
  top : D.TopologicallyWellFormed (width P.w)
  equal : ∀ j < 2^b, Has (Bus.panel P.D P.w) D (fun x => x.t / 2^b = j)
  high : ∀ j < 2^b, Has (Bus.panel P.D P.w) D (upper P b C j)
  low : ∀ u < 2^b, Has (Bus.panel P.D P.w) D (lower P b u)

theorem prepare (l : b ≤ P.w) (C : RawCircuit) (wf : C.WellFormed (width P.w)) :
    ∃ D, Ready P b C D ∧ D.length ≤ C.length + 12*(P.w+2^b+1) := by
  have ok := original (Bus.panel P.D P.w) wf
  obtain ⟨A,a,head⟩ := (compare_heads (C := C) P wf.2).make wf.2
  obtain ⟨B,c,grid⟩ := Bus.grid_small a.top (Bus.time (D := P.D) (w := P.w) a.top) l
  have pre := a.trans c
  have hi (j : ℕ) (h : j ∈ Finset.range (2^b)) :
      Calc (Bus.panel P.D P.w) B 1 (upper P b C j) :=
    (pre.keep ok).calc.and (grid.highLe j ((Finset.mem_range.mp h).trans_le (by omega))).calc
  obtain ⟨E,e,high⟩ := Bus.batch (P := upper P b C) _ hi c.top
  have lo (u : ℕ) (h : u ∈ Finset.range (2^b)) :
      Calc (Bus.panel P.D P.w) E 3 (lower P b u) := by
    have lt := Finset.mem_range.mp h
    have matchHead := (e.keep (grid.lowEq u lt)).calc.and (e.keep (c.keep head)).calc
    exact (e.keep (grid.lowLe u lt)).calc.and matchHead.neg
  obtain ⟨D,d,low⟩ := Bus.batch (P := lower P b) _ lo e.top
  refine ⟨D,⟨d.top,fun j h => d.keep (e.keep (grid.highEq j (by omega))),
    fun j h => d.keep (high _ (Finset.mem_range.mpr h)),
    fun u h => low _ (Finset.mem_range.mpr h)⟩,?_⟩
  have charge := (pre.trans (e.trans d)).fee
  rw [Finset.card_range] at charge
  have := Nat.two_pow_pos b
  omega

theorem quotient {T : ℕ} (small : T < 2^(b+b)) : T / 2^b < 2^b := by
  apply Nat.div_lt_of_lt_mul
  rwa [← pow_add]

theorem split (C : RawCircuit) (x : Reading P.D P.w) (T : ℕ) :
    (upper P b C (T/2^b) x ∧ (x.t/2^b = T/2^b → lower P b (T%2^b) x)) ↔
      inv P C x.t x.m x.a x.v = true ∧ x.t ≤ T ∧ ¬ (x.t = T ∧ x.a = heads x.m) := by
  have a := Nat.div_add_mod x.t (2^b)
  have u := Nat.div_add_mod T (2^b)
  constructor
  · rintro ⟨⟨pass,le⟩,test⟩
    refine ⟨pass,?_,?_⟩
    · rcases lt_or_eq_of_le le with lt|eq
      · exact ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mp lt).le.trans (Nat.div_mul_le_self T _)
      have lo := (test eq).1
      rw [eq] at a
      omega
    rintro ⟨eq,hit⟩
    exact (test (by rw [eq])).2 ⟨by rw [eq],hit⟩
  rintro ⟨pass,le,miss⟩
  refine ⟨⟨pass,Nat.div_le_div_right le⟩,fun eq => ?_⟩
  rw [eq] at a
  exact ⟨by omega, fun hit => miss ⟨by have := hit.1; omega,hit.2⟩⟩

end
end CoastlineQ.Own.Slice.Bank
#print axioms CoastlineQ.Own.Slice.Bank.prepare
#print axioms CoastlineQ.Own.Slice.Bank.split
