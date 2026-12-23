import OwnSliceMaskData
import OwnSlots
import OwnMeet

/-! Remove the ordered mandatory pair at a single time. Every bit
of the two addresses, both tape tags and all clock bits are charged.
The supplied raw circuit is used once with its original semantics. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open Bus (Field Calc Digit)
open scoped Classical
noncomputable section

variable {X : Type} {S : Bus.Inputs X} {D : RawCircuit} {w : ℕ} {f g : X → ℕ}

private theorem digits {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w)
    (eq : ∀ i < w, (a/2^i % 2 = 1 ↔ b/2^i % 2 = 1)) : a = b := by
  induction w generalizing a b with
  | zero => rw [pow_zero] at ha hb; omega
  | succ w ih =>
    have low := eq 0 (Nat.succ_pos _)
    simp only [pow_zero,Nat.div_one] at low
    have high : a/2 = b/2 := by
      apply ih
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mpr (by rw [← pow_succ]; exact ha)
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mpr (by rw [← pow_succ]; exact hb)
      intro i hi
      simpa only [Nat.div_div_eq_div_mul,pow_succ'] using eq (i+1) (by omega)
    omega

private theorem equal_fields (a : Field S D w f) (b : Field S D w g) :
    Calc S D (4*w+1) (fun x => f x = g x) := by
  have bit (i : ℕ) (hi : i < w) : Calc S D 3 (fun x => Digit f i x ↔ Digit g i x) := by
    have u := (a.reads i hi).calc
    have v := (b.reads i hi).calc
    apply ((u.imp v).and (v.imp u)).adjust le_rfl
    exact fun _ => ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩
  apply (Bus.all (P := fun i x => Digit f i x ↔ Digit g i x) (List.range w)
    (fun i h => bit i (List.mem_range.mp h))).adjust (by rw [List.length_range])
  intro x
  constructor
  · exact fun h => digits (a.fit x) (b.fit x) (fun i l => h i (List.mem_range.mpr l))
  intro eq i _
  simp only [Digit,eq]

private theorem fixed_time (a : Field S D w f) {T : ℕ} (small : T < 2^w) :
    Calc S D (2*w+1) (fun x => f x = T) := by
  have bit (i : ℕ) (hi : i < w) : Calc S D 1 (fun x => Digit f i x ↔ T/2^i % 2 = 1) := by
    apply (Bus.choose (a.reads i hi) (decide (T/2^i % 2 = 1))).adjust le_rfl
    intro x
    rw [decide_eq_decide]
  apply (Bus.all (P := fun i x => Digit f i x ↔ T/2^i % 2 = 1) (List.range w)
    (fun i h => bit i (List.mem_range.mp h))).adjust (by rw [List.length_range])
  intro x
  constructor
  · exact fun h => digits (a.fit x) small (fun i l => h i (List.mem_range.mpr l))
  intro eq i _
  simp only [Digit,eq]

private theorem ordered {Q : Type} (m : Meta Q) (a : Addr) :
    (a 0 = .work m.workHead ∧ a 1 = .out m.outHead) ↔ a = heads m := by
  constructor
  · rintro ⟨l,r⟩
    funext i
    fin_cases i
    · exact l
    exact r
  rintro rfl
  exact ⟨rfl,rfl⟩

private theorem filter (P : Packet) (T : ℕ) (fit : T < 2^P.w) :
    Calc (Bus.panel P.D P.w) [] (10*P.w+9) (fun x => ¬ (x.t = T ∧ x.a = heads x.m)) := by
  let R := Bus.panel P.D P.w
  have top := Bus.initial R
  have stamp := fixed_time (Bus.time (D := P.D) (w := P.w) top) fit
  have left : Calc R [] (4*P.w+3) (fun x => x.a 0 = .work x.m.workHead) := by
    have tag := (Bus.side (D := P.D) (w := P.w) 0 top).calc.neg
    have eq := equal_fields (Bus.number (D := P.D) (w := P.w) 0 top) (Bus.work top)
    apply (tag.and eq).adjust (by omega)
    intro x
    simp only [Bus.addrNo,Bus.workNo]
    cases x.a 0 <;> simp [Bus.isOut,index]
  have right : Calc R [] (4*P.w+2) (fun x => x.a 1 = .out x.m.outHead) := by
    have tag := (Bus.side (D := P.D) (w := P.w) 1 top).calc
    have eq := equal_fields (Bus.number (D := P.D) (w := P.w) 1 top) (Bus.out top)
    apply (tag.and eq).adjust (by omega)
    intro x
    simp only [Bus.addrNo,Bus.outNo]
    cases x.a 1 <;> simp [Bus.isOut,index]
  apply (stamp.and (left.and right)).neg.adjust (by omega)
  intro x
  exact not_congr (and_congr Iff.rfl (ordered _ _))

theorem mask (P : Packet) (T : ℕ) (small : T < 2^P.w) (C : RawCircuit)
    (wf : C.WellFormed (width P.w)) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length ≤ C.length+11*(P.w+1) ∧
      ∀ t m a v, NativeFits P.w t m a →
        (inv P G t m a v = true ↔ inv P C t m a v = true ∧ ¬ (t = T ∧ a = heads m)) := by
  obtain ⟨D,d,h⟩ := (filter P T small).make (Bus.initial (Bus.panel P.D P.w))
  obtain ⟨E,e,fee,read⟩ := Bus.output d.top h
  obtain ⟨G,g,price,test⟩ := merge (P := P) wf e
  have cost : D.length ≤ 10*P.w+9 := by simpa using d.fee
  refine ⟨G,g,by omega,?_⟩
  intro t m a v fit
  rw [test,NativeJoin.meet,Bool.and_eq_true]
  apply and_congr Iff.rfl
  let x : Bus.Reading P.D P.w := ⟨t,m,a,v,fit⟩
  change (E.eval? ((Bus.panel P.D P.w).bits x)).getD false = true ↔ _
  rw [read x,Option.getD_some]
  exact (show ∀ {p : Prop} {d : Decidable p}, @decide p d = true ↔ p from
    fun {_ _} => decide_eq_true_iff)

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.mask
