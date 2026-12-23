import PlainWindow

/-! A control with arbitrarily many level-two conflicts and an
elementary correct policy. The same fixed higher level works for all
lengths. The only missing address is always 11. -/
namespace BarrierRoundTrip.Plain.Control
open Complexity
open Stars (W edge stem)
open scoped Classical
noncomputable section

def zig : ℕ → W
  | 0 => []
  | n+1 => false :: true :: zig n
def tape : ℕ → W
  | 0 => [false]
  | n+1 => false :: true :: tape n

theorem terminal (n : ℕ) : tape n ++ [true]=zig (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false::true::(tape n++[true]) = false::true::zig (n+1)
    rw [ih]

theorem forced_pairs {read : W → List ℕ} (n : ℕ) (p w : W)
    (pre : p++zig n <+: w)
    (constant : ∀ u v : W, u <+: w → v <+: w → read u=read v) :
    Trace.chain read p w n := by
  induction n generalizing p with
  | zero => rw [zig,List.append_nil] at pre;exact pre
  | succ n ih =>
    let v := p++[false]
    let t := v++[true]
    have ext : t++zig n <+: w := by
      simpa only [t,v,List.append_assoc,List.cons_append,List.nil_append,zig] using pre
    have tw := (List.prefix_append t _).trans ext
    have vw := (List.prefix_append v [true]).trans tw
    have pw := (List.prefix_append p [false]).trans vw
    exact ⟨p,v,false,⟨List.prefix_rfl,List.prefix_rfl,tw,constant _ _ pw vw⟩,ih t ext⟩

theorem low (n : ℕ) (c d : Bool) (w : W)
    (e : edge (board (tape n)) [c,d] w) :
    Trace.chain (Trace.look wide 2 (formula (tape n)).encode) (stem [c,d]) w (n+1) := by
  have pre := (forced_suffix _ e).2
  rw [terminal] at pre
  have upper := SAT.ThreeSAT.witness_length_le _ _ e.2.1
  rw [board,Static.pack,pairFst_pair] at upper
  exact forced_pairs _ _ _ pre fun u v a b =>
    blind _ _ _ (a.length_le.trans upper) (b.length_le.trans upper)

theorem at_bit (n j : ℕ) (b : Bool) (atJ : (zig n)[j]?=some b) :
    b=true ↔ j%2=1 := by
  induction n generalizing j with
  | zero => simp [zig] at atJ
  | succ n ih =>
    rcases j with _|_|j
    · change some false=some b at atJ
      cases atJ;decide
    · change some true=some b at atJ
      cases atJ;decide
    · exact (ih j atJ).trans (by omega)

theorem parity {p u : W} (even : p.length%2=0) {n : ℕ} {b : Bool}
    (hit : Trace.occurs p (p++zig n) u b) : b=true ↔ u.length%2=1 := by
  have read : (p++zig n)[u.length]?=some b := by
    obtain ⟨t,e⟩ := hit.2
    rw [← e,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have le := hit.1.length_le
  rw [List.getElem?_append_right le] at read
  exact (at_bit _ _ _ read).trans (by omega)

theorem high :
    ∃ k, ∀ n : ℕ, ∀ c d : Bool, [c,d]≠[true,true] →
      ∃ w, edge (board (tape n)) [c,d] w ∧
        Trace.clean (Trace.look wide k (formula (tape n)).encode) (stem [c,d]) w := by
  obtain ⟨k,read⟩ := higher
  refine ⟨k,fun n c d ne => ⟨_,actual (tape n) c d ne,?_⟩⟩
  rw [terminal]
  rintro ⟨u,v,b,first,next,pre,eq⟩
  have through := (List.prefix_append _ _).trans pre
  have even : (stem [c,d]).length%2=0 := by
    rw [stem,List.length_append,PanelFormula.length_candidate,List.length_cons,List.length_cons,
      List.length_nil]
  have left := parity (p:=stem [c,d]) (n:=n+1) (u:=u) (b:=b) even ⟨first,next.trans through⟩
  have right := parity (p:=stem [c,d]) (n:=n+1) (u:=v) (b:= !b) even
    ⟨first.trans ((List.prefix_append _ _).trans next),pre⟩
  have diff := (left.trans (read _ _ _ eq)).trans right.symm
  cases b <;> simp at diff

theorem comparison :
    (∀ n : ℕ, (∀ a, spare (board (tape n)) a ↔ a=[true,true]) ∧
      Stars.live (board (tape n)) [false,false] ∧
      ∀ w, edge (board (tape n)) [false,false] w →
        Trace.chain (Trace.look wide 2 (formula (tape n)).encode)
          (stem [false,false]) w (n+1)) ∧
    ∃ k, ∀ n : ℕ, ∃ w, edge (board (tape n)) [false,false] w ∧
        Trace.clean (Trace.look wide k (formula (tape n)).encode) (stem [false,false]) w := by
  obtain ⟨k,all⟩ := high
  exact ⟨fun n => ⟨unique _,⟨_,actual _ _ _ (by decide)⟩,low n false false⟩,
    k,fun n => all n false false (by decide)⟩
end
end BarrierRoundTrip.Plain.Control
#print axioms BarrierRoundTrip.Plain.Control.low
#print axioms BarrierRoundTrip.Plain.Control.parity
#print axioms BarrierRoundTrip.Plain.Control.high
#print axioms BarrierRoundTrip.Plain.Control.comparison
