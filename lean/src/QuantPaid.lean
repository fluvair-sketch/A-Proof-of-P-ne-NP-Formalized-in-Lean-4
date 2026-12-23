import QuantRows
import QuantPrint
import ThirdUseOther

/-! Pay once for the final Boolean function of the common labels.
No list of locally successful programs, chosen rows or time bounds
is placed in the packet. The checker still uses the full native query. -/
namespace CoastlineQ.Quant
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits width query fixed check trialBitLength invariantOfCode)
open scoped Classical
noncomputable section

variable {α : Type} {P : Packet} {φ : Bits → α} {N B : ℕ}

def realized (P : Packet) (φ : Bits → α) (N : ℕ) :=
  ∃ (C : RawCircuit) (s : Finset α), Native.within P.w N C ∧
    (∀ x : Bits, x.length=width P.w → C.eval? x=some (value φ s x)) ∧
    ∀ r∈rows P, Native.clears P.D P.w P.d P.cfg P.state C r

theorem readback {C : RawCircuit} {s : Finset α}
    (ok : ∀ x : Bits, x.length=width P.w → C.eval? x=some (value φ s x)) :
    invariantOfCode (k:=2) P.D P.w C=reader P φ s := by
  funext t m a v
  change (C.eval? (query P.D P.w t m a v)).getD false=
    value φ s (query P.D P.w t m a v)
  rw [ok _ (fixed m a v)]
  rfl

theorem realize [Fintype α]
    (cheap : Print.Affordable (width P.w) B φ)
    (bill : Print.charge (width P.w) B (Fintype.card α)≤N^3) :
    coherent P φ ↔ realized P φ N := by
  unfold coherent Horn.solves
  rw [union]
  constructor
  · rintro ⟨s,all⟩
    obtain ⟨C,u,l,out⟩ := Print.emit (by unfold width;omega) cheap (fun i => decide (i∈s))
    refine ⟨C,s,⟨u,l.trans bill⟩,out,fun r hr => ?_⟩
    rw [Native.clears,readback (P:=P) (φ:=φ) (s:=s) out]
    exact all r hr
  · rintro ⟨C,s,_,out,h⟩
    refine ⟨s,fun r hr => ?_⟩
    have ok := h r hr
    rw [Native.clears,readback (P:=P) out] at ok
    exact ok

theorem full [Fintype α]
    (cheap : Print.Affordable (width P.w) B φ)
    (bill : Print.charge (width P.w) B (Fintype.card α)≤N^3) :
    Horn.samples (yes P φ) (rows P) (Fintype.card α+1) ↔ realized P φ N :=
  (helly P φ).symm.trans (realize cheap bill)

theorem one_support [Fintype α]
    (cheap : Print.Affordable (width P.w) B φ)
    (bill : Print.charge (width P.w) B (Fintype.card α)≤N^3) :
    ∃ S : Finset Bits, (∀ r∈S, r∈left P) ∧ S.card≤Fintype.card α ∧
      (realized P φ N ↔ ∀ r∈right P, ∃ b, Horn.obey (yes P φ) S b ∧ yes P φ r b) := by
  rw [←realize cheap bill]
  exact exchange _ _

theorem ordinary (h : realized P φ N) :
    Native.simultaneous P.D P.w P.d N P.cfg P.state := by
  obtain ⟨C,_,w,_,ok⟩ := h
  exact ⟨C,w,fun _ m => ok _ ((Native.words_iff _ _).mp m)⟩

theorem packet {dom body : Language} {size : Bits → ℕ} {p : Bits}
    (link : Bridge.Link dom body size p P.D P.w P.d P.cfg P.state)
    (h : realized P φ p.length) : Original dom size body p := by
  obtain ⟨C,s,u,_,out⟩ := h
  exact ⟨link.legal,C.encode,u.2,fun r hr =>
    (link.row _ u.2 _ hr).mpr (out _ (hr.trans link.size))⟩

/-- One successful signed literal per native row. Storing all the
other observations and the programs themselves is unnecessary. -/
def forces (P : Packet) (r x : Bits) (b : Bool) :=
  x.length=width P.w ∧ ∀ R : Bits → Bool, R x=b → check P.D P.w P.d P.cfg P.state R r=true

def compatible (P : Packet) (φ : Bits → α) (T : Finset Bits) :=
  ∃ (pick : Bits → Bits) (bit : Bits → Bool),
    (∀ r∈T, forces P r (pick r) (bit r)) ∧
    ∀ r∈T, ∀ u∈T, φ (pick r)=φ (pick u) → bit r=bit u

theorem literal_iff (T : Finset Bits) : compatible P φ T ↔ ∃ b, Horn.obey (yes P φ) T b := by
  constructor
  · rintro ⟨pick,bit,h,agree⟩
    let S := (T.filter (fun r => bit r=true)).image (fun r => φ (pick r))
    refine ⟨S,fun r hr => (h r hr).2 (value φ S) ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [value,decide_eq_true_iff]
    constructor
    · intro m
      obtain ⟨u,t,e⟩ := Finset.mem_image.mp m
      obtain ⟨hu,hb⟩ := Finset.mem_filter.mp t
      exact (agree r hr u hu e.symm).trans hb
    · exact fun p => Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,p⟩,rfl⟩
  · rintro ⟨s,h⟩
    have chooseOne (r : Bits) : ∃ x, r∈T → forces P r x (value φ s x) := by
      by_cases t : r∈T
      · obtain ⟨x,l,ok⟩ := Native.one_row (raw:=P.D) (w:=P.w) (d:=P.d)
          (c:=P.cfg) (state:=P.state) (R:=value φ s) r (h r t)
        exact ⟨x,fun _ => ⟨l,ok⟩⟩
      · exact ⟨[],fun p => (t p).elim⟩
    choose pick good using chooseOne
    exact ⟨pick,fun r => value φ s (pick r),good,fun r _ u _ e => by simp only [value,e]⟩

theorem signed [Fintype α]
    (cheap : Print.Affordable (width P.w) B φ)
    (bill : Print.charge (width P.w) B (Fintype.card α)≤N^3) :
    realized P φ N ↔ ∀ T : Finset Bits, (∀ r∈T, r∈rows P) →
      T.card≤Fintype.card α+1 → compatible P φ T := by
  simp only [literal_iff,←full cheap bill,Horn.samples]

theorem reads {m : ℕ} (chosen : Fin m → Fin (width P.w))
    (n : 1024≤N) (w : P.w=2*N+3) (room : 2^m≤Native.limit N) :
    realized P (Print.readBits chosen) N ↔
    ∀ T : Finset Bits, (∀ r∈T, r∈rows P) → T.card≤2^m+1 →
      compatible P (Print.readBits chosen) T := by
  have price : Print.charge (width P.w) 1 (Fintype.card (Fin m → Bool))≤N^3 := by
    rw [Print.charge_one,Fintype.card_pi_const,Fintype.card_bool,w,
      show width (2*N+3)=14*N+27 by unfold width;omega]
    exact (Table.mono (Nat.sub_le_sub_right (Nat.mul_le_mul_left 7 room) 6)).trans (Native.fee n).2
  rw [signed (Print.affordable_readBits chosen) price,Fintype.card_pi_const,Fintype.card_bool]

end
end CoastlineQ.Quant
#print axioms CoastlineQ.Quant.full
#print axioms CoastlineQ.Quant.one_support
#print axioms CoastlineQ.Quant.signed
#print axioms CoastlineQ.Quant.reads
