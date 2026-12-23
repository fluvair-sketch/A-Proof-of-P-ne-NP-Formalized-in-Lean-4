import OwnPortTree

/-! A single public formula. Either read a bit at an address of
the code or append a public suffix to that very code and ask the
extension question on this fixed formula. The suffix may depend on
all earlier replies. -/
namespace CoastlineQ.Own.Port
open Complexity Complexity.CircuitCode
open PNP.Replay PNP.Transfer
open PNP.PrefixLanguage (Live)
open Needle (Bits)
open scoped Classical
noncomputable section

def Legal (Q : Bits → Bits → Bool) (φ : Bits) : {r h : ℕ} → Dialogue Bool r h → Prop
  | _,_,.stop _ => True
  | _,_,.read _ next => ∀ x, Legal Q φ (next x)
  | _,_,.ask f next =>
    (∃ v, ∀ code, f code=Q φ (code++v)) ∧ ∀ x, Legal Q φ (next x)

namespace Board
variable {E r h : ℕ} (b : Board E) (Q : Bits → Bits → Bool)

def solves (p : Dialogue Bool r h) :=
  Legal Q b.commonCNF.encode p ∧ ∀ i, p.call (b.codes i).encode=b.row i

theorem scan_set (S : Finset (Slot E)) (r h : ℕ) (room : S.card≤r+1) :
    ∃ p : Dialogue Bool r h, Legal Q b.commonCNF.encode p ∧
      ∀ i∈S, p.call (b.codes i).encode=b.row i := by
  induction r generalizing S with
  | zero =>
    by_cases many : S.Nonempty
    · obtain ⟨k,hk⟩ := many
      refine ⟨.stop (b.row k),trivial,fun i l => ?_⟩
      rw [Finset.card_le_one.mp room i l k hk];rfl
    exact ⟨.stop [],trivial,fun _ a => (many ⟨_,a⟩).elim⟩
  | succ r ih =>
    by_cases many : S.Nonempty
    · obtain ⟨k,hk⟩ := many
      obtain ⟨u,ok,works⟩ := ih (S.erase k) (by rw [Finset.card_erase_of_mem hk];omega)
      let next := fun z : Option Bool =>
        if z=some false then (Dialogue.stop (r:=r) (h:=h) (b.row k)) else u
      refine ⟨.read (b.site k) next,?_,fun i hi => ?_⟩
      · intro z
        unfold next
        split
        · trivial
        exact ok
      rw [Dialogue.call,Dialogue.run]
      dsimp only [next]
      by_cases hit : i=k
      · rw [ite_eq_left (b.probe.mpr hit),hit];rfl
      rw [ite_eq_right (mt b.probe.mp hit)]
      exact works _ (Finset.mem_erase.mpr ⟨hit,hi⟩)
    exact ⟨.stop [],trivial,fun _ a => (many ⟨_,a⟩).elim⟩

theorem scan_prefix (v : Bits) (r h : ℕ) (room : 2^(E-v.length)≤r+1) :
    ∃ p : Dialogue Bool r h, Legal Q b.commonCNF.encode p ∧
      ∀ i, v <+: name i → p.call (b.codes i).encode=b.row i := by
  obtain ⟨p,l,g⟩ := b.scan_set Q (sectionAt E v) r h ((Board.room E v).trans room)
  exact ⟨p,l,fun i hit => g i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)⟩

theorem split_bit {v w : Bits} {a : Bool} (head : v <+: w) (short : v.length<w.length)
    (hit : a=true ↔ v++[true] <+: w) : v++[a] <+: w := by
  obtain ⟨s,eq⟩ := head
  subst w
  cases s with
  | nil => simp at short
  | cons c s =>
    rw [List.prefix_append_right_inj] at hit ⊢
    cases c <;> cases a <;> simp_all

theorem split_cost {m h r : ℕ} (room : 2^(m+1)≤2^(h+1)*(r+1)) :
    2^m≤2^h*(r+1) := by
  rw [pow_succ',pow_succ',Nat.mul_assoc] at room
  exact Nat.le_of_mul_le_mul_left room (by decide)

theorem build (correct : ∀ z u, Q z u=true ↔ Live z u)
    (v : Bits) (r h : ℕ) (room : 2^(E-v.length)≤2^h*(r+1)) :
    ∃ p : Dialogue Bool r h, Legal Q b.commonCNF.encode p ∧
      ∀ i, v <+: name i → p.call (b.codes i).encode=b.row i := by
  induction h generalizing v with
  | zero =>
    rw [pow_zero,one_mul] at room
    exact b.scan_prefix Q v r 0 room
  | succ h ih =>
    by_cases more : v.length<E
    · have lower : 2^(E-(v.length+1))≤2^h*(r+1) := by
        apply split_cost
        rw [show E-(v.length+1)+1=E-v.length by omega]
        exact room
      have rest (bit : Bool) := ih (v++[bit]) (by simpa using lower)
      choose next valid yes using rest
      let ask := fun c => Q b.commonCNF.encode (c++(v++[true]))
      refine ⟨.ask ask next,⟨⟨v++[true],fun _ => rfl⟩,valid⟩,fun i l => ?_⟩
      have rule : ask (b.codes i).encode=true ↔ v++[true] <+: name i := by
        unfold ask
        rw [correct]
        exact b.top i _ (by simp;omega)
      have short : v.length<(name i).length := by rw [name_size];exact more
      exact yes _ i (split_bit l short rule)
    exact b.scan_prefix Q v r (h+1) (by rw [Nat.sub_eq_zero_of_le (le_of_not_gt more),pow_zero];omega)

theorem exact_budget (correct : ∀ z u, Q z u=true ↔ Live z u) (r h : ℕ) :
    (∃ p : Dialogue Bool r h, b.solves Q p) ↔ 2^E≤2^h*(r+1) := by
  constructor
  · rintro ⟨p,_,work⟩
    exact Dialogue.trade b p work
  intro possible
  obtain ⟨p,valid,g⟩ := b.build Q correct [] r h (by simpa using possible)
  exact ⟨p,valid,fun i => g i List.nil_prefix⟩

theorem reader (s : PNP.Weaving.Supply) (r h : ℕ) :
    (∃ p : Dialogue Bool r h, b.solves s.reader.answers p) ↔ 2^E≤2^h*(r+1) :=
  b.exact_budget s.reader.answers s.correct r h

end Board
end
end CoastlineQ.Own.Port
#print axioms CoastlineQ.Own.Port.Board.build
#print axioms CoastlineQ.Own.Port.Board.exact_budget
#print axioms CoastlineQ.Own.Port.Board.reader
