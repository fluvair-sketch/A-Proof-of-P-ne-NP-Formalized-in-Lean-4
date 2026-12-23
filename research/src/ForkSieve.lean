import ForkCritical

/-! There is only one obstruction after all ordinary conditions
are met: a double yes at one counterfactual key. All other rows
in that same key can be discarded in favor of either mirror. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

def ordinary (P : Packet) (F : Verdict.Rule P.D.toTM) (C : RawCircuit) :=
  ∀ z∈CoastlineQ.Quant.rows P, ¬Cut.ghost P F 0 z → clears P.D P.w P.d P.cfg P.state C z
def conflict (P : Packet) (F : Verdict.Rule P.D.toTM) (C : RawCircuit) (i : Key) :=
  active P i ∧ yes P F C i false ∧ yes P F C i true

theorem cut (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (codec : Stop.Codec P) :
    complete P C ↔ ordinary P F C ∧ ¬∃ i, conflict P F C i := by
  constructor
  · refine fun u => ⟨fun r l _ => u r l,?_⟩
    rintro ⟨i,e,p,q⟩
    exact clash neg au codec u e p q
  rintro ⟨ord,local_ok⟩ z l
  by_cases h : Cut.ghost P F 0 z
  · by_contra bad
    obtain ⟨t,m,a,v,k⟩ := Pivot.actual codec.fit h
    obtain ⟨e,f⟩ := focus k
    exact local_ok ⟨_,e,f C (Pivot.old_values k.decoded k.step.2.1 k.head k.danger bad)⟩
  exact ord z l h

theorem every (h : real D pad) (g : ordinary (pack D pad) (rule D) C)
    (l : C.encode.length≤(page D pad).length^3) :
    ∃ i, conflict (pack D pad) (rule D) C i := by
  by_contra b
  exact (not_lt.mpr l) (over h ((cut (P:=pack D pad) (negative h)
    (Cut.author D) (Verdict.codec h)).mpr ⟨g,b⟩))

theorem admits (h : real D pad) {H : ℕ}
    (w : Cut.Windows (pack D pad) (page D pad).length H) :
    ∃ C : RawCircuit, within (pack D pad).w (page D pad).length C ∧
      ordinary (pack D pad) (rule D) C ∧ ∃ i, conflict (pack D pad) (rule D) C i := by
  obtain ⟨C,z,x⟩ := Cut.dark_code w (Cut.author D) (Verdict.enter D pad)
  have b : ordinary (pack D pad) (rule D) C := by
    intro r l q
    by_contra v
    have t := Pivot.timed.mp (x _ l v)
    exact q (Pivot.timed.mpr (lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) t))
  exact ⟨C,z,b,every h b z.2⟩

end
end KnotRoundTrip.Next.Shore.Fork
