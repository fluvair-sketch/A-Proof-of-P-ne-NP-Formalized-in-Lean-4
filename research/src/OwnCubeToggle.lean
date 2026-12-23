import OwnBareCompile

/-! The unmodified code reads a chosen cutoff from the same clock
bank. A single changed unary separator selects a positive cutoff.
The suffix and every other bit of the baseline code remain fixed. -/
namespace CoastlineQ.Own.Cube.Toggle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Quant
open Bus (Reading Inputs Has Calc)
open Slice.Bank (Ready upper lower quotient)
open Needle (available reserve)
open scoped Classical
noncomputable section

variable {X : Type}

private def accept (P : Packet) (C : RawCircuit) (T : ℕ) (x : Reading P.D P.w) :=
  inv P C x.t x.m x.a x.v = true ∧ x.t ≤ T ∧ ¬ (x.t = T ∧ x.a = Slice.heads x.m)

private theorem tail (P : Packet) (b T₀ : ℕ) (C : RawCircuit)
    (S : Inputs X) (f : X → Reading P.D P.w) (time : X → ℕ)
    (bound : ∀ x, time x < 2^(b+b))
    (equal : ∀ k < 2^b, Has S [] (fun x => (f x).t/2^b = k))
    (high : ∀ k < 2^b, Has S [] (fun x => upper P b C k (f x)))
    (present : ∀ k < 2^b, Has S [] (fun x => Bare.selected b (time x) k))
    (low : ∀ k < 2^b, Has S [] (fun x =>
      Bare.selected b (time x) k ∧ lower P b (time x%2^b) (f x)))
    (center : Calc S [] 2 (fun x => accept P C T₀ (f x))) :
    ∃ E : RawCircuit, E.WellFormed S.w ∧ E.length ≤ 7*(2^b+1) ∧
      ∀ x, (Binary.observe E (S.bits x) = true ↔
        accept P C (if time x = 0 then T₀ else time x) (f x)) := by
  let check (k : ℕ) (x : X) := Bare.selected b (time x) k →
    upper P b C k (f x) ∧ ((f x).t/2^b = k →
      Bare.selected b (time x) k ∧ lower P b (time x%2^b) (f x))
  have branch (k : ℕ) (h : k < 2^b) : Calc S [] 3 (check k) :=
    (present k h).calc.imp ((high k h).calc.and ((equal k h).calc.imp (low k h).calc))
  have all := Bus.all (P := check) (List.range (2^b))
    (fun k h => branch k (List.mem_range.mp h))
  have empty := Bus.all (P := fun k x => ¬ Bare.selected b (time x) k)
    (List.range (2^b)) (fun k h => (present k (List.mem_range.mp h)).calc.neg)
  obtain ⟨D,d,ans⟩ := (all.and (empty.imp center)).make (Bus.initial S)
  obtain ⟨E,ok,n,read⟩ := Bus.output d.top ans
  refine ⟨E,ok,?_,fun x => ?_⟩
  · have cost := d.fee
    rw [List.length_range,List.length_nil] at cost
    omega
  rw [Binary.observe,read x,Option.getD_some]
  refine (show ∀ {p : Prop} {a : Decidable p}, @decide p a = true ↔ p from
    fun {_ _} => decide_eq_true_iff).trans ?_
  simp only [List.mem_range,check]
  by_cases blank : time x = 0
  · simp [blank,Bare.selected]
  rw [ite_eq_right blank]
  have q := quotient b (bound x)
  have pick : Bare.selected b (time x) (time x/2^b) := ⟨Nat.pos_of_ne_zero blank,rfl⟩
  have sem := Slice.Bank.split P b C (f x) (time x)
  constructor
  · rintro ⟨tests,_⟩
    have chosen := tests _ q pick
    exact sem.mp ⟨chosen.1,fun h => (chosen.2 h).2⟩
  intro yes
  obtain ⟨a,h⟩ := sem.mpr yes
  refine ⟨?_,fun none => (none _ q pick).elim⟩
  rintro k _ ⟨_,rfl⟩
  exact ⟨a,fun e => ⟨pick,h e⟩⟩

private theorem shared (P : Packet) (b T₀ : ℕ) (C D : RawCircuit)
    (g : Ready P b C D) (key : T₀ < 2^(b+b)) :
    ∃ E, E.WellFormed (2*available (Bus.panel P.D P.w) D+1+2*2^b) ∧ E.length ≤ 7*(2^b+1) ∧
      ∀ (x : Reading P.D P.w) (T : ℕ), T < 2^(b+b) →
        (Binary.observe E (Bare.values D (available (Bus.panel P.D P.w) D)
          b T (decide (lower P b (T%2^b) x)) ((Bus.panel P.D P.w).bits x)) = true ↔
          accept P C (if T = 0 then T₀ else T) x) := by
  let R := Bus.panel P.D P.w
  let J := Bare.panel R D b (lower P b) g.top
  have flags (k : ℕ) (l : k < 2^b) := Bare.flags (S := R) (low := lower P b) g.top k l
  have center : Calc J [] 2 (fun x => accept P C T₀ x.1) := by
    have h := quotient b key
    have u := Bare.kept (S := R) (b := b) (low := lower P b) g.top (g.high _ h)
    have v := Bare.kept (S := R) (b := b) (low := lower P b) g.top (g.equal _ h)
    have r := Bare.kept (S := R) (b := b) (low := lower P b) g.top
      (g.low _ (Nat.mod_lt T₀ (Nat.two_pow_pos b)))
    apply (u.calc.and (v.calc.imp r.calc)).adjust le_rfl
    exact fun x => Slice.Bank.split P b C x.1 T₀
  obtain ⟨E,ok,fee,read⟩ := tail P b T₀ C J Prod.fst (fun x => x.2.val) (fun x => x.2.isLt)
    (fun k l => Bare.kept g.top (g.equal k l)) (fun k l => Bare.kept g.top (g.high k l))
    (fun k l => (flags k l).1) (fun k l => (flags k l).2) center
  exact ⟨E,ok,fee,fun x T lt => read (x,⟨T,lt⟩)⟩

private theorem charged (P : Packet) (C D E : RawCircuit) {b s T i : ℕ}
    (price : D.length ≤ C.length+12*(P.w+2^b+1))
    (avail : Native.width P.w+D.length = s) (clock : T < 2^(b+b)) (fee : E.length ≤ 7*(2^b+1)) :
    (Bare.program D s b T i++E).length ≤ Bare.budget P b C := by
  have room : 38 ≤ Bare.overhead P.D := by unfold Bare.overhead Bare.cost; omega
  have budget := Nat.mul_le_mul_right (P.w+2^b+1) room
  rw [List.length_append,Bare.count _ _ _ _ _ clock,Bare.budget]
  unfold Native.width at avail
  omega

theorem compile (P : Packet) (H b T₀ : ℕ) (l : b ≤ P.w) (clock : H < 2^(b+b))
    (key : T₀ ≤ H) (C : RawCircuit) (wf : C.WellFormed (Native.width P.w)) :
    ∃ B, Bare.GoodCode P (Bare.budget P b C) B ∧ Needle.Reads P C B T₀ ∧
      ∀ t < H, ∃ G i, Bare.GoodCode P (Bare.budget P b C) G ∧
        Needle.Flip G.encode B.encode i ∧ Needle.Reads P C G (t+1) := by
  let S := Bus.panel P.D P.w
  obtain ⟨D,g,price⟩ := Slice.Bank.prepare P b l C wf
  let s := Native.width P.w+D.length
  have big : 4 ≤ s := by unfold s Native.width; omega
  obtain ⟨E,ok,fee,agree⟩ := shared P b T₀ C D g (key.trans_lt clock)
  have use (T : ℕ) (small : T ≤ H) :
      ∃ i < s, Bare.GoodCode P (Bare.budget P b C) (Bare.program D s b T i++E) ∧
        Needle.Reads P C (Bare.program D s b T i++E) (if T = 0 then T₀ else T) := by
    obtain ⟨i,cheap,read⟩ := g.low (T%2^b) (Nat.mod_lt _ (Nat.two_pow_pos _))
    have topT := small.trans_lt clock
    let W := Bare.program D s b T i
    have top : W.TopologicallyWellFormed (Native.width P.w) := Bare.valid g.top rfl big cheap b T
    have len : 2*s+1+2*2^b = Native.width P.w+W.length := by
      rw [show W.length = D.length+s+1+2*2^b from Bare.count _ _ _ _ _ topT]
      unfold s
      omega
    have works := Needle.attach top len ok
    have bill : (W++E).length ≤ Bare.budget P b C := charged P C D E price rfl topT fee
    refine ⟨i,cheap,⟨works,bill⟩,fun t m a v fits => ?_⟩
    let x : Bus.Reading P.D P.w := ⟨t,m,a,v,fits⟩
    have pre : D.TopologicallyWellFormed (S.bits x).length := by rw [S.size]; exact g.top
    have total : (S.bits x).length + D.length = s := by rw [S.size]; rfl
    have y := Bare.view pre total big (read x) b T
    change Binary.observe (W++E) (S.bits x) = true ↔ _
    rw [Binary.observe,show (W++E).eval? (S.bits x) = _ from Needle.eval y ok.1]
    exact agree x T topT
  obtain ⟨i,_,good,base⟩ := use 0 (Nat.zero_le _)
  refine ⟨_,good,base,fun t ht => ?_⟩
  obtain ⟨k,lo,legal,pass⟩ := use (t+1) ht
  exact ⟨_,Bare.place (D++reserve s) E s (2^b) ((t+1)/2^b) k,legal,
    Bare.bits (D++reserve s) E s _ _ _ big (quotient b (lt_of_le_of_lt ht clock)) lo,pass⟩

end
end CoastlineQ.Own.Cube.Toggle
#print axioms CoastlineQ.Own.Cube.Toggle.compile
